#!/usr/bin/env python3
"""Check MediaModels.lean against the pinned media-model code.

    python3 -B checks/MediaModels.py UPSTREAM_ROOT

Needs lean on PATH and the Python standard library.

1. Every upstream file it uses has the pinned digest.
2. Formulas, thresholds, tables and one Scala function are read from the
   source, written out as Lean, and proved equal to the definitions. This holds
   for all inputs, given the short translators below.
3. The original Python functions and the Lean definitions agree on random
   inputs. Functions are cut from the source unmodified. NumPy, pandas,
   scikit-learn, TensorFlow and PyTorch are small exact stand-ins, so this
   checks X's logic and not those libraries or float rounding.

There is no Scala, Java or BotMaker runtime here. For those files, only the
parts in step 2 are compared by machine. The rest was read by hand.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from types import ModuleType, SimpleNamespace as NS
import ast
import contextlib
import hashlib
import io
import json
import math
import os
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
PROXY = "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/"
DESC = PROXY + "model_descriptors/"
RULES = "botmaker-rules/scarecrow/"
ROWS_NOTEBOOK = "clip/notebooks/create_gcs_language_image_dataset.ipynb"
DIGESTS = {
    "adult-content/calibration.py":
        "cf89f8a1cec0a023bfd90c99df43051fa6aea826841a012938044484f2d22752",
    "adult-content/dataset_utils.py":
        "49e7dbdd3f0446368fdeeae538a39113d1d4bacf559105628ac2f870963a5496",
    "botmaker-rules/scarecrow/bot/NSFW_Card_Image_Media_To_URL_Verdict.bot":
        "28bb4d68a8f4b26d6cee8a71c449246edf243c973fa666a88f1cfaac9053acae",
    "botmaker-rules/scarecrow/bot/NSFW_Grok_Generated_Image_To_URL_Verdict.bot":
        "f5a83f059a76aebdb9d87fd7bb90167d0f099b2c1b18edefcfbad8bfa34faf59",
    "botmaker-rules/scarecrow/bot/NsfwTweetMediaProcessor.bot":
        "959e928d0444eb1f43d16292ea2e729ea395941d7687a0aab8293c7782e5e806",
    "botmaker-rules/scarecrow/bot/ViolenceAndGore_ImageModel_MTT.bot":
        "a85bc843668ddff0f91c6a0f476262526f81e06fafd7a399b690c9cc3d7fe1bd",
    "botmaker-rules/scarecrow/derived-feature/IsHighPrecisionNsfw.df":
        "c3b809fcc68c2e9dcd2ecbcf65306c443540266eb344b124326fc02117aefec0",
    "botmaker-rules/scarecrow/derived-feature/IsHighPrecisionNsfwNewModelLogic.df":
        "6176db4d30e22aabd6ba73f57feb45e2be2b6e3ff9502c5b779ff18b8c7bafa3",
    "botmaker-rules/scarecrow/derived-feature/IsHighRecallNsfw.df":
        "260d757570fe987348b7750b139d0f2b46605ef5a2f27c0d51a283fbe747d65d",
    "botmaker-rules/scarecrow/derived-feature/IsHighRecallNsfwNewModelLogic.df":
        "2cfac67efc4361180e0e8414c15e7d68cf5f775e6ee4a6a24c74ae66f3aae774",
    "botmaker-rules/scarecrow/derived-feature/IsNearPerfectNsfw.df":
        "df0ecec1d8afbf13eb3a7afcbc57fb300fbf7860c34ed5eb7c06085f0f7143a5",
    "botmaker-rules/scarecrow/derived-feature/IsNearPerfectNsfwNewModelLogic.df":
        "42183ac33045ed19b4b58bb3026e44bf916ed810c838aeaf73d8f369691cccc5",
    "botmaker/scarecrow_features/src/main/java/com/twitter/scarecrow/features/FeaturesOfMediaUpdate.java":
        "c69a67c9c0198478aca385c44fd2c16c3aa90254ba89ab5d20576f406b901a59",
    "clip/keras_model.py":
        "bb7df23375eef35064019f09be75a774af5f418683f08fe906d0dbbdfc2b3aeb",
    "clip/model.py":
        "9d52cb6e9d07ff20109b60f11a499fd822d78489864ddb417392353312c8931f",
    "clip/modules.py":
        "9c7046957707e3ae499bb825d0cdc3851fbe673556d8e938b87832ecf5f2a675",
    "clip/notebooks/create_gcs_language_image_dataset.ipynb":
        "89f434a8c99f5dfe9f850bd8e1254d80e48f9a5c6d6e8cf838e50e58a8e44cfc",
    "clip/scripts/export_dbv2_image_model.py":
        "0beda5797391d11aff55b08345fc2cd08265b65e853756278267d7e0570015e8",
    "clip/training.py":
        "6dfc00e0c3e27ca59a82d0185c86a213b1620fd22e4d35db6294c08c72f68f01",
    "clip/utils/data_utils.py":
        "80e3fd3e84a899de902bbf64e30a480e2410046a0db8866c94e0354d0017ed37",
    "clip/utils/model_utils.py":
        "f9bf5a0631f64b5fc792bb6a8240bdf922777a39da50b162eb94f80a287cff04",
    "clip/utils/train_utils.py":
        "b04ff9a1567bf2fe564e96a56dc5bad443b2a5ee03f276d8000e278f3bb88e7d",
    "media-model-proxy/src/main/resources/com/twitter/tunables/cortex_media_annotator/instances.json":
        "3510d41b869142182b01666d19b15f78d1d1f93d568dcbdc5e05fb35f6f31b5d",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/app/ModelClientValidator.scala":
        "44312a14b403c7551f1afdcfef783cc2cb99188e07a91136d9e862c98bc25b88",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/clients/SwitchingModelClient.scala":
        "748eb1b3d5dfb0715a48501c5ca7b7f80e43e812785d9f9132670cb25e96487b",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/config/Tunables.scala":
        "2fa656b750e46011744cf6b2735340809148fb895569af556f6c4df0a6dfba87",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/controllers/ProxyController.scala":
        "fccd876fff5820323cb6d5fa5fca7f37ddf49168f82f3df6df3b65df1e03e139",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/CategoryClassificationEmbeddingsModelDescriptor.scala":
        "0105b4986dddd7c3aaba99612b30ecaefa2554bf854c5ea05a40c372a0119cec",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/CategoryClassificationModelDescriptor.scala":
        "4aa15705a8c367cf8e25965f5f4036f52d8c59b9492977558c94d99df3a68ee0",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/FingerprintingModelDescriptor.scala":
        "0aef9e0784bf7ff896dfc31d5b3ae1408734f589e2743abeeb9ab1788e7ec645",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/FingerprintingV2ModelDescriptor.scala":
        "af95ac1caf78fdb752e0b1a309c30d171eef005348fa406bf2889f1ef103e21c",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/HatefulSymbolRecognitionModelDescriptor.scala":
        "64ad6046e3aa1e6486b2a67da443da741d60d65e850725a17545b7b6cfd62678",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ModelDescriptor.scala":
        "d3fa61bb2131562ac50743b97c36cb5eaf24127ac805c8fc47b890bd461769b3",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ModelDescriptorRegistry.scala":
        "c3ac23fa0571e606d6f92393f0116ef29b9b429cbc0187a00c40843f7bdebdb0",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ViolenceAndGoreModelDescriptor.scala":
        "34ed0d834e2f32568e7af2f3713d000a868e64eb9ad8bfab276f6c8e68ac19f8",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/XXNsfwModelDescriptor.scala":
        "40ce64f231b162d67163bb3ea4ebbfb259c518f63e4032775d198461c627042b",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/services/BlobStoreService.scala":
        "08cb7947f9cfc10a8bd343d4d9737562b3a1bfce712d20ff536e77dd83f7f9cb",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/services/ModelsService.scala":
        "001d99371ebbfe65c64261b67ea65261d4667c1abd7a6824575336ea8513cf32",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/util/ScribeLogger.scala":
        "e82ffb727ad4d9bbf471ccf1615c5976e280e80f72ab7266dbe48f0649e8bfe1",
    "media-model-proxy/src/main/thrift/com/twitter/cortex_media_annotator/annotate.thrift":
        "da55d6ca874d767d74f8117ca722c004e770d0765769bdcc4dd551d1960fb0b6",
    "pnsfwmedia/model_experimental.py":
        "077cac99d150bc53bdc84b2e18b0c06e8b17e23716f5d2a4435a80425af84862",
}


def load_sources(root):
    src = {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"{path} is not the pinned version")
        src[path] = data.decode()
    return src


def find(text, pattern, flags=re.S):
    found = re.search(pattern, text, flags)
    if not found:
        raise SystemExit(f"source does not contain {pattern!r}")
    return found.group(1)


# --- Cutting functions out of the source ------------------------------------------

def node(src, path, name):
    """The syntax tree of a function. `Class.method` names a method."""
    here = ast.parse(src[path])
    for part in name.split("."):
        (here,) = [n for n in here.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == part]
    return here


def cut(src, path, names, **scope):
    """Run the original text of the named functions with stand-ins for their globals."""
    for name in names:
        f = node(src, path, name)
        f.decorator_list = []
        exec(compile(ast.Module([f], []), path, "exec"), scope)
    return scope


# --- Step 2: Python expressions as Lean -------------------------------------------

class Lean:
    """Translate a small set of Python expressions. Anything else raises."""
    OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.FloorDiv: "/", ast.Mod: "%"}
    CMP = {ast.Eq: "=", ast.GtE: "≥", ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">"}

    def __init__(self, names=None, ratio=False):
        self.names, self.ratio = names or {}, ratio

    def __call__(self, e):
        text = ast.unparse(e)
        if text in self.names:
            return self.names[text]
        if isinstance(e, ast.Name):
            return e.id
        if isinstance(e, ast.Constant) and type(e.value) in (int, float):
            return lean(str(e.value))
        if isinstance(e, ast.BinOp):
            a, b = self(e.left), self(e.right)
            if self.ratio and isinstance(e.op, ast.Div):  # counts divide as rationals
                return f"((({a} : Nat) : Rat) / (({b} : Nat) : Rat))"
            return f"({a} {self.OPS[type(e.op)]} {b})"
        if isinstance(e, ast.Compare) and len(e.ops) == 1:
            return f"({self(e.left)} {self.CMP[type(e.ops[0])]} {self(e.comparators[0])})"
        if isinstance(e, ast.BoolOp) and isinstance(e.op, ast.Or):
            return "(" + " ∨ ".join(map(self, e.values)) + ")"
        if isinstance(e, ast.IfExp):
            return f"(if {self(e.test)} then {self(e.body)} else {self(e.orelse)})"
        raise SystemExit(f"cannot translate {text}")


def lean(text):
    """A decimal as an unreduced fraction, `0.95` as `95 / 100`."""
    whole, _, digits = text.partition(".")
    if "e" in text:
        raise SystemExit(f"cannot translate {text}")
    return f"(({int(whole + digits)} : Rat) / {10 ** len(digits)})" if digits else f"({int(whole)} : Rat)"


def returned(f):
    (r,) = [n.value for n in ast.walk(f) if isinstance(n, ast.Return)]
    return r


def assigned(f, name):
    (v,) = [n.value for n in ast.walk(f) if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == name]
    return v


def camel(name):
    return "." + name[0].lower() + name[1:]


def scala_map(text, name):
    """Right-hand side of a Scala `name = Set(…)`, `Seq(…)` or `Map(…)`."""
    start = re.search(name + r"[^=]*= *\{?\s*(?:Set|Seq|Map)\(", text).end()
    depth = 1
    for i in range(start, len(text)):
        depth += {"(": 1, ")": -1}.get(text[i], 0)
        if not depth:
            return text[start:i]


def equalities(src):
    """(name, Lean statement, proof) for each formula and table read from the source."""
    out = []

    def eq(name, statement, proof="rfl"):
        out.append((name, statement, proof))

    cal = "adult-content/calibration.py"
    at = node(src, cal, "Metrics.at_threshold")
    count = Lean({"0": "(0 : Nat)", "1": "(1 : Rat)"}, ratio=True)
    for var, args in (("precision", "tp fp"), ("recall", "tp fn"), ("fp_rate", "fp tn")):
        eq(var, f"∀ tp fp tn fn : Nat, {count(assigned(at, var))} = ratio {args}", "fun _ _ _ _ => rfl")
    cells = {v: ast.unparse(assigned(at, v)) for v in ("tn", "fn", "tp", "fp")}
    assert cells == {"tn": "cm[0][0]", "fn": "cm[1][0]", "tp": "cm[1][1]", "fp": "cm[0][1]"}, cells
    assert ast.unparse(returned(at)) == "[threshold, precision, recall, fp_rate]"

    e = Lean({"n": "(n : Rat)"})(returned(node(src, "clip/utils/train_utils.py", "get_avg")))
    eq("get_avg", f"∀ (prev_avg x : Rat) (n : Nat), {e} = getAvg prev_avg x n", "fun _ _ _ => rfl")

    gelu = returned(node(src, "clip/modules.py", "GeLU.forward"))
    (tanh,) = [n for n in ast.walk(gelu) if isinstance(n, ast.Call) and ast.unparse(n.func) == "torch.tanh"]
    names = {"math.sqrt(2 / math.pi)": "c", "torch.pow(x, 3)": "(x * x * x)"}
    names[ast.unparse(tanh)] = f"tanh {Lean(names)(tanh.args[0])}"
    eq("gelu", f"∀ (tanh : Rat → Rat) (c x : Rat), {Lean(names)(gelu)} = gelu tanh c x",
       "by intro t c x; unfold gelu; grind")

    norm = returned(node(src, "clip/modules.py", "LayerNorm.forward"))
    ln = Lean({"self.a_2": "(1 : Rat)", "self.b_2": "(0 : Rat)", "self.eps": "eps", "mean": "average xs"})(norm)
    eq("layer_norm", f"∀ (std eps : Rat) (xs : List Rat), xs.map (fun x => {ln}) = layerNorm std eps xs",
       "by intro s e xs; unfold layerNorm; congr 1; funext x; simp only [Rat.div_def]; grind")

    write = node(src, "clip/utils/data_utils.py", "write_dataset_to_gcs_tfrecords")
    (flush,) = [n.test for n in ast.walk(write) if isinstance(n, ast.If) and "samples_per_record" in ast.unparse(n.test)]
    n = Lean()
    n.names = {"0": "0", "1": "1"}
    eq("shard_step", "∀ (samples_per_record nsamples i : Nat) (x : Nat) (st : List Nat × List (Nat × List Nat)), "
       f"shardStep samples_per_record nsamples st (x, i) = if {n(flush)} then "
       f"([], st.2 ++ [({n(assigned(write, 'shard'))} + 1, st.1 ++ [x])]) else (st.1 ++ [x], st.2)",
       "fun _ _ _ _ _ => rfl")

    data = src["clip/utils/data_utils.py"]
    for name, field in (("PRETRAINED", "pretrained"), ("TWITTER", "twitter")):
        for suffix, part in (("MEANS", "means"), ("STDEVS", "stdevs")):
            values = find(data, rf"^{name}_{suffix} = \((.*?)\)", re.M).split(",")
            eq(f"{field}_{part}", f"{field}.{part} = [{', '.join(lean(v.strip()) for v in values)}]",
               "by decide +kernel")

    # Scala tables
    for path, name in (("XXNsfw", "nsfwSupported"), ("ViolenceAndGore", "violenceSupported")):
        cats = re.findall(r"\w+", scala_map(src[f"{DESC}{path}ModelDescriptor.scala"], "supportedCategories"))
        eq(name, f"{name} = [{', '.join(map(camel, cats))}]")
    models = re.findall(r"MediaModel\.(\w+) ->", src[DESC + "ModelDescriptorRegistry.scala"])
    eq("registered", f"registered = [{', '.join(camel(m) for m in models)}]")
    for path, model in (("CategoryClassification", ".categoryClassification"),
                        ("CategoryClassificationEmbeddings", ".categoryClassificationEmbeddings"),
                        ("Fingerprinting", ".fingerprinting"), ("FingerprintingV2", ".fingerprintingV2"),
                        ("HatefulSymbolRecognition", ".hatefulSymbolRecognition"),
                        ("ViolenceAndGore", ".violenceAndGore"), ("XXNsfw", ".xxNsfw")):
        text = src[f"{DESC}{path}ModelDescriptor.scala"]
        feature = find(text, r'mediaFeatureId = new Feature\.\w+\(\s*"([^"]+)"')
        eq("feature" + model.replace(".", "_"),
           f"∀ k, ∃ t, features k (some .tweetImage) {model} = .ok ⟨{json.dumps(feature)}, t⟩",
           "fun _ => ⟨_, rfl⟩")
        assert text.count("DeepbirdClient.Builder(") == 1, path
        blocked = re.findall(r"MediaCategory\.(\w+) -> features\.\w+", text)
        assert blocked == (["TweetGif", "DmGif"] if path.startswith("Category") else []), (path, blocked)
    for path, name in (("XXNsfw", "nsfwLabels"), ("Fingerprinting", "fingerprintLabels"),
                       ("FingerprintingV2", "fingerprintLabels")):
        labels = re.findall(r'"([^"]+)" ->', scala_map(src[f"{DESC}{path}ModelDescriptor.scala"], r"labels\(\)"))
        eq(f"{path}_labels", f"{name} = [{', '.join(map(json.dumps, labels))}]")

    # translateModelSupportedMediaCategory, branch by branch
    body = find(src[DESC + "ModelDescriptor.scala"], r"translateModelSupportedMediaCategory\(.*?= \{(.*)\n  \}")
    pieces = re.split(r"\}\s*else\s*", re.sub(r"\s+", " ", body))
    chain = []
    for piece in pieces[:-1]:
        test, value = re.fullmatch(r" ?if \((.*)\) \{ Return\((.*)\) ", piece).groups()
        test = {"supportedCategories.contains(mediaCategory)": "s.contains c"}.get(test) or \
            re.sub(r"MediaCategoryUtil\.is(\w+)\(mediaCategory\)", lambda m: f"k.{m[1].lower()} c", test)
        value = "c" if value == "mediaCategory" else camel(value.removeprefix("MediaCategory."))
        chain.append(f"if {test} then some {value} else ")
    assert pieces[-1].startswith("{ Throw( new MediaCategoryNotSupportedException("), pieces[-1]
    eq("translate", f"∀ (k : Kinds) (s : List Category) (c : Category), ({''.join(chain)}none : Option Category) = translateCategory k s c", "fun _ _ _ => rfl")

    # Rule thresholds
    df = lambda name: src[f"{RULES}derived-feature/{name}.df"]
    hp = find(df("IsHighPrecisionNsfwNewModelLogic"), r"Threshold = ([\d.]+);\s*Exists\(precisionNewNsfw\) && precisionNewNsfw >= ")
    np_ = find(df("IsNearPerfectNsfwNewModelLogic"), r"Threshold = ([\d.]+);\s*Exists\(precisionNewNsfw\) && precisionNewNsfw >= ")
    for name, cut_ in (("isHighPrecision", hp), ("isNearPerfect", np_)):
        eq(name, f"∀ c p r, {name} ⟨c, some p, r⟩ = decide ({lean(cut_)} ≤ p)", "fun _ _ _ => rfl")
    recall = df("IsHighRecallNsfwNewModelLogic")
    eq("recallLimit", '∀ c, recallLimit c = if c = "TWEET_VIDEO" then '
       f"{lean(find(recall, r'ForVideo = ([\d.]+)'))} else {lean(find(recall, r'ForNonVideo = ([\d.]+)'))}",
       "fun _ => rfl")
    bot = src[RULES + "bot/ViolenceAndGore_ImageModel_MTT.bot"]
    eq("violence_image", f'violenceCut "TWEET_IMAGE" = some (.above '
       f"{lean(find(bot, r'precisionThreshold = if \(category == .TWEET_IMAGE.\) \{ ([\d.]+) \}'))})", "by decide +kernel")
    raw = re.findall(r'category == "(\w+)"\) \{ ([\d.]+) \}', find(bot, r"rawScoreThreshold =(.*?);"))
    assert [c for c, _ in raw] == ["TWEET_VIDEO", "AVATAR_IMAGE", "BANNER_IMAGE"], raw
    for category, value in raw:
        eq(f"violence_{category}", f'violenceCut "{category}" = some (.atLeast {lean(value)})', "by decide +kernel")
    media = src[RULES + "bot/NsfwTweetMediaProcessor.bot"]
    value = find(media, r'label == "3" &&\s*Exists\(score\) &&\s*score > ([\d.]+)')
    eq("near_perfect_media", f'∀ s, tweetMediaLabels "3" (some s) = if {lean(value)} < s then '
       '["NSFW_NEAR_PERFECT", "NSFW_HIGH_PRECISION"] else ["NSFW_HIGH_PRECISION"]',
       "by intro s; by_cases h : (99 : Rat)/100 < s <;> simp [tweetMediaLabels, h]")
    seconds = find(src[RULES + "bot/NSFW_Card_Image_Media_To_URL_Verdict.bot"],
                   r"verdictCreationTime - \(CurrentTimeMs\(\)/1000\) > \(([\d *]+)\)")
    eq("card_age", f"(60 * 60 * 1000 : Int) = {seconds}", "by decide")
    return out


def check_text(src):
    """Single facts that notes/MediaModels.md relies on."""
    java = src["botmaker/scarecrow_features/src/main/java/com/twitter/scarecrow/features/FeaturesOfMediaUpdate.java"]
    assert find(java, r'"xxnsfw"\.equals\(tagLabel\.toLowerCase\(\)\)\) \{\s*String featureKeySuffix = "(\w+)"') == "NewNsfw"
    assert java.count("probability > bucket.getThreshold()") == 3
    export = src["clip/scripts/export_dbv2_image_model.py"]
    assert "means=data_utils.PRETRAINED_MEANS" in export and "stdevs=data_utils.PRETRAINED_STDEVS" in export
    (call,) = [n for n in ast.walk(node(src, "clip/keras_model.py", "TwitterCLIPKeras.preprocess_image"))
               if isinstance(n, ast.Call) and ast.unparse(n.func) == "data_utils.clip_preproc_val"]
    assert [k.arg for k in call.keywords] == ["output_image_shape"]
    val = node(src, "clip/utils/data_utils.py", "clip_preproc_val").args
    assert [ast.unparse(d) for d in val.defaults] == ["TWITTER_MEANS", "TWITTER_STDEVS", "True"]
    train = node(src, "clip/utils/data_utils.py", "clip_preproc_train")
    assert any(isinstance(n, ast.Expr) and ast.unparse(n) == "tf.transpose(image, [2, 0, 1])" for n in train.body)
    keys = set(re.findall(r'Key\[Double\]\("([^"]+)"\)', src[PROXY + "config/Tunables.scala"]))
    ids = {t["id"] for t in json.loads(src[
        "media-model-proxy/src/main/resources/com/twitter/tunables/cortex_media_annotator/instances.json"])["tunables"]}
    assert len(keys) == len(ids) == 2 and not keys & ids
    assert "clamp(self.clip_model.logit_scale.exp(), max=100)" in src["clip/model.py"]


# --- Step 3: exact stand-ins for the libraries -------------------------------------

class Col(list):
    def __ge__(self, t): return Col(x >= t for x in self)
    def __lt__(self, t): return Col(x < t for x in self)
    def __eq__(self, t): return Col(x == t for x in self)
    def __and__(self, o): return Col(a and b for a, b in zip(self, o, strict=True))
    def to_numpy(self): return list(self)


class Frame:
    """Named columns, rows chosen by a boolean mask, and `size` counting cells."""

    def __init__(self, rows, columns):
        self.columns = {c: Col(r[i] for r in rows) for i, c in enumerate(columns)}

    def rows(self): return list(zip(*self.columns.values()))
    size = property(lambda s: sum(map(len, s.columns.values())))
    def __setitem__(self, name, values): self.columns[name] = Col(values)

    def __getitem__(self, key):
        if isinstance(key, str):
            return self.columns[key]
        return Frame([r for r, k in zip(self.rows(), key, strict=True) if k], list(self.columns))


def confusion_matrix(truth, guess):
    """One row and column for each class that occurs, in sorted order."""
    classes = sorted(set(truth) | set(guess))
    return [[sum(t == a and g == b for t, g in zip(truth, guess, strict=True)) for b in classes] for a in classes]


class IsotonicRegression:
    """The max-min formula for the isotonic fit, which is not the algorithm in the Lean file."""

    def __init__(self, **kw):
        assert kw == {"y_min": 0, "y_max": 1, "increasing": True, "out_of_bounds": "clip"}

    def fit(self, xs, ys):
        knots = sorted(set(xs))
        group = [[y for x, y in zip(xs, ys, strict=True) if x == k] for k in knots]
        n = len(knots)
        tot, num = [sum(g) for g in group], [len(g) for g in group]
        avg = lambda j, k: Q(sum(tot[j:k + 1])) / sum(num[j:k + 1])
        self.knots = knots
        self.fit_ = [max(min(avg(j, k) for k in range(i, n)) for j in range(i + 1)) for i in range(n)]
        assert all(0 <= y <= 1 for y in self.fit_)
        return self

    def at(self, q):
        xs, ys = self.knots, self.fit_
        if q <= xs[0]:
            return ys[0]
        for a, b, c, d in zip(xs, xs[1:], ys, ys[1:]):
            if q <= b:
                return c + (q - a) * (d - c) / (b - a)
        return ys[-1]

    def predict(self, qs): return [self.at(q) for q in qs]


def module(name, **kw):
    m = ModuleType(name)
    m.__dict__.update(kw)
    return m


def show(values):
    return " ".join(f"{Q(v).numerator}/{Q(v).denominator}" for v in values)


def calibration_cases(rng, src):
    fake = {
        "numpy": module("numpy", float32="float32", sort=sorted, array=list,
                        linspace=lambda a, b, n, dtype: [Q(i, n - 1) for i in range(n)]),
        "pandas": module("pandas", DataFrame=lambda rows, columns: Frame(rows, columns)),
        "sklearn": module("sklearn"),
        "sklearn.isotonic": module("sklearn.isotonic", IsotonicRegression=IsotonicRegression),
        "sklearn.metrics": module("sklearn.metrics", confusion_matrix=confusion_matrix),
    }
    old = {k: sys.modules.get(k) for k in fake}
    sys.modules.update(fake)
    try:
        cal = module("calibration", _Q=Q)
        tree = ast.fix_missing_locations(ExactDivision().visit(ast.parse(src["adult-content/calibration.py"])))
        exec(compile(tree, "calibration.py", "exec"), cal.__dict__)
    finally:
        for k, v in old.items():
            sys.modules.pop(k) if v is None else sys.modules.__setitem__(k, v)
    ok = 0
    for case in range(700):
        size, grid = rng.randint(1, 14), rng.choice([3, 5, 9])
        low = 0 if case % 9 == 0 else 1
        rows = [(Q(rng.randint(low, 40 - low), 40), rng.choice([0, 1] if case % 7 else [1])) for _ in range(size)]
        ts = [Q(i, grid - 1) for i in range(grid)]
        try:
            got = cal.calibrate_scores(Frame(rows, ["pred", "label"]), ts).columns
            assert list(got) == ["thresholds_adult", "precision_at_thresholds_adult", "recall_at_thresholds_adult",
                                 "false_positive_rate_at_thresholds_adult", "probability_at_thresholds_adult"]
            want, ok = show(v for row in zip(*got.values()) for v in row), ok + 1
        except (ValueError, IndexError):  # max() of nothing, or a missing confusion matrix cell
            want = "none"
        yield f"C {grid} {show(v for r in rows for v in r)}", want
    assert 200 < ok < 690, ok


class ExactDivision(ast.NodeTransformer):
    """`a / b` becomes `_Q(a) / b`, so integer division gives a fraction instead of a float."""

    def visit_BinOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Div):
            n.left = ast.Call(ast.Name("_Q", ast.Load()), [n.left], [])
        return n


class Mat(list):
    """Rows of a matrix, with the tensor operations that the CLIP code uses. Norms must be rational."""

    def norm(self, dim, keepdim):
        assert dim == -1 and keepdim
        return [root(sum(v * v for v in r)) for r in self]

    def __truediv__(self, n): return Mat([v / m for v in r] for r, m in zip(self, n, strict=True))
    def __rmul__(self, k): return Mat([k * v for v in r] for r in self)
    def t(self): return Mat(map(list, zip(*self)))
    def __matmul__(self, o): return Mat([sum(a * b for a, b in zip(r, c, strict=True)) for c in o.t()] for r in self)


def root(q):
    r = Q(math.isqrt(Q(q).numerator), math.isqrt(Q(q).denominator))
    assert r * r == q
    return r


def clip_cases(rng, src):
    logits = cut(src, "clip/utils/model_utils.py", ["create_logits"])["create_logits"]
    normalize = cut(src, "clip/model.py", ["TwitterCLIP.normalize_outputs"],
                    np=NS(ndarray=tuple), tf=NS(Tensor=tuple))["normalize_outputs"]
    triples = [(3, 4, 0), (4, 0, 3), (1, 2, 2), (2, 3, 6), (-2, 6, 3), (0, 0, 5), (2, -1, 2), (-4, 4, 7), (0, -5, 12)]
    for _ in range(400):
        a, b = ([rng.choice(triples) for _ in range(rng.randint(1, 3))] for _ in range(2))
        e = Q(rng.randint(1, 300), rng.randint(1, 3))
        make = lambda rows: normalize(Mat([Q(v) for v in r] for r in rows))
        left, right = logits(make(a), make(b), min(e, Q(100)))
        rows = lambda m: show(v for r in m for v in r)
        body = show(v for r in a + b for v in (*r, root(sum(x * x for x in r))))
        yield f"L {len(a)} {show([e])} {body}", f"{rows(left)} | {rows(right)}"

    gelu = cut(src, "clip/modules.py", ["GeLU.forward"], math=NS(sqrt=lambda _: Q(4, 5), pi=math.pi),
               torch=NS(tanh=lambda x: x / (1 + abs(x)), pow=lambda x, n: x ** n))["forward"]
    for _ in range(300):
        x = Q(rng.randint(-60, 60), rng.randint(1, 9))
        want = gelu(None, Exact(x))
        yield f"G {show([x])}", show([want.v])
    ln = cut(src, "clip/modules.py", ["LayerNorm.forward"])["forward"]
    for _ in range(300):
        xs, std = [Q(rng.randint(-9, 9)) for _ in range(rng.randint(1, 6))], Q(rng.randint(1, 9), 4)

        class Row(list):
            def dim(self): return 1
            def mean(self, axis, keepdim): assert axis == 0 and keepdim; return sum(self) / len(self)
            def std(self, axis, keepdim): assert axis == 0 and keepdim; return std
            def __sub__(self, m): return Row(v - m for v in self)
            def __rmul__(self, k): return Row(k * v for v in self)
            def __truediv__(self, d): return Row(v / d for v in self)
            def __add__(self, c): return Row(v + c for v in self)
        got = ln(NS(a_2=1, b_2=0, eps=Q(1, 10 ** 6)), Row(xs))
        yield f"N {show([std] + xs)}", show(got)
    avg = cut(src, "clip/utils/train_utils.py", ["get_avg"])["get_avg"]
    for _ in range(200):
        xs, acc = [Q(rng.randint(-50, 50), 7) for _ in range(rng.randint(1, 12))], Q(0)
        for i, x in enumerate(xs):
            acc = avg(acc, x, i)
        yield f"A {show(xs)}", show([acc])
    train = node(src, "clip/training.py", "train")
    (save,) = [n.test for n in ast.walk(train) if isinstance(n, ast.If) and "save_interval" in ast.unparse(n.test)]
    assert ".take(config.num_training_steps + 1)" in src["clip/training.py"]
    save = compile(ast.Expression(save), "training.py", "eval")
    for _ in range(100):
        n, every = rng.randint(0, 40), rng.randint(1, 15)
        steps = [s for s in range(n + 1) if eval(save, {"step": s, "config": NS(save_interval=every, num_training_steps=n)})]
        yield f"K {show([n, every])}", show(steps)


class Exact:
    """A number that turns decimal floats in the source into the fractions they are written as."""
    def __init__(self, v): self.v = v.v if isinstance(v, Exact) else Q(str(v)) if isinstance(v, float) else Q(v)
    def __add__(self, o): return Exact(self.v + Exact(o).v)
    def __mul__(self, o): return Exact(self.v * Exact(o).v)
    def __truediv__(self, o): return Exact(self.v / Exact(o).v)
    def __pow__(self, n): return Exact(self.v ** n)
    def __abs__(self): return Exact(abs(self.v))
    __radd__, __rmul__ = __add__, __mul__


def image_cases(rng, src):
    size = {}
    tf = NS(float64="float64", int32="int32", shape=lambda im: im.shape,
            cast=lambda x, t: (Q(x) if size["exact"] else float(x)) if t == "float64" else int(x),
            greater=lambda a, b: a > b, cond=lambda c, a, b: a() if c else b(),
            math=NS(round=round, maximum=max), expand_dims=lambda im, a: im,
            compat=NS(v1=NS(image=NS(resize_area=lambda im, hw, align_corners: size.update(hw=hw) or im))),
            squeeze=lambda im: NS(set_shape=lambda s: None))
    resize = cut(src, "clip/utils/data_utils.py", ["aspect_preserving_resize"], tf=tf)["aspect_preserving_resize"]
    rounding = 0
    for _ in range(3000):
        h, w, s = rng.randint(1, 5000), rng.randint(1, 5000), rng.choice([1, 7, 200, 224, 256, 336])
        out = []
        for exact in (True, False):
            size["exact"] = exact
            resize(NS(shape=(h, w, 3)), s)
            out.append(size["hw"])
        rounding += out[0] != out[1]
        yield f"R {show([h, w, s])}", show(out[0])
    print(f"Image sizes that change when float64 replaces exact arithmetic: {rounding} of 3000")


def text_cases(rng, src):
    # RE2's \s is [\t\n\f\r ]. Python's also has the vertical tab, so spell it out.
    def replace(text, pattern, to):
        return re.sub(pattern.replace(r"\S", r"[^\t\n\f\r ]").replace(r"\s", r"[\t\n\f\r ]"), to, text)
    tf = NS(strings=NS(regex_replace=replace, strip=lambda t: t.strip(" \t\n\v\f\r"), length=len),
            cond=lambda c, a, b: a() if c else b(), constant=lambda t: t)
    clean = cut(src, "clip/utils/data_utils.py", ["clean_text"], tf=tf)["clean_text"]
    parts = ["http", "htt", "http://a.b", "h", "p", " ", "  ", "\n", "\t", "\r", "\r\n", "\f", "\v", "word", "x", "https", "tp:"]
    for _ in range(4000):
        text = "".join(rng.choice(parts) for _ in range(rng.randint(0, 9)))
        out = clean({"tweet_text": text}, text_field="tweet_text")["tweet_text"]
        yield "T " + " ".join(str(ord(c)) for c in text), " ".join(str(ord(c)) for c in out)


def shard_cases(rng, src):
    files = []

    class Writer:
        def __init__(self, name): self.name = name
        def __enter__(self): files.append((self.name, [])); return self
        def __exit__(self, *a): pass
        def write(self, record): files[-1][1].append(record)
    tf = NS(string="s", int64="i", float32="f", io=NS(TFRecordWriter=Writer),
            train=NS(Features=lambda feature: feature,
                     Example=lambda features: NS(SerializeToString=lambda: features["id"][0])))
    scope = cut(src, "clip/utils/data_utils.py", ["write_dataset_to_gcs_tfrecords"], tf=tf, os=os, np=NS(ndarray=tuple),
                tqdm=NS(tqdm=lambda it, unit: it), _bytestring_feature=list, _int64_feature=list, _float_feature=list)
    tensor = lambda v: NS(numpy=lambda: v, dtype="i")
    for _ in range(600):
        n, per = rng.randint(0, 30), rng.randint(1, 9)
        total = n if rng.random() < .7 else rng.randint(1, 30)
        files.clear()
        with contextlib.redirect_stdout(io.StringIO()):
            scope["write_dataset_to_gcs_tfrecords"]([{"id": tensor(i)} for i in range(n)], "d", "b",
                                                    samples_per_record=per, nsamples=total or None)
        want = " | ".join(f"{int(name[-14:-9])} : " + " ".join(map(str, ids)) for name, ids in files)
        yield f"S {show([n, per, total])}", want

    cells = json.loads(src[ROWS_NOTEBOOK])["cells"]
    (cell,) = [c for c in ("".join(c["source"]) for c in cells) if c.startswith("for ridx in range(")]
    code = compile(cell, "notebook", "exec")
    for i in range(150):
        lo = rng.randint(0, 5)
        hi, step = lo + rng.randint(1, 40), rng.randint(1, 12)
        read = set()

        class Dataset:
            def __init__(self, **kw): pass
            def create_dataset(self, cache_dir, row_restriction, with_media_only):
                a, b = map(int, re.fullmatch(r"WHERE rk >= (\d+) AND rk <= (\d+)", row_restriction).groups())
                read.update(range(a, b + 1))
                return [{}]
        names = dict.fromkeys(["project_id", "dataset_id", "table_id", "element_spec", "media_field", "download_image_size",
                               "http_urls", "bq_compute_project", "dataset_path", "gs_bucket"])
        with contextlib.redirect_stdout(io.StringIO()):
            exec(code, names | dict(min_ridx=lo, max_ridx=hi, max_cache_imgs=step, ridx_field="rk", nrecords_per_cache=5,
                                    tempfile=NS(TemporaryDirectory=lambda: contextlib.nullcontext("unused")),
                                    MediaCacheBqDataset=Dataset, tqdm=NS(tqdm=lambda it, unit: it),
                                    write_dataset_to_gcs_tfrecords=lambda **kw: None))
        assert read <= set(range(lo, hi + 1))
        yield f"W {show([lo, hi, step])}", show(sorted(read))


def pnsfw_cases(rng, src):
    path, prefix = "pnsfwmedia/model_experimental.py", "source_user.hss.user_health_scores."
    tf = NS(float32="f", cast=lambda x, t: Q(x) if isinstance(x, bool) else Exact(x),
            math=NS(log=lambda x: x.v * x.v + Q(1, 3), equal=lambda a, b: a == Q(b)),
            keras=NS(layers=NS(Concatenate=lambda axis: lambda xs: [v for x in xs for v in (x if isinstance(x, list) else [x])])))
    scope = cut(src, path, ["Model.call", "Model._get_final_feature_tensor"], tf=tf)
    config = ast.unparse(node(src, path, "get_feature_config"))
    for name in ("agatha_calibrated_nsfw_score", "nsfw_text_user_score", "nsfw_consumer_follower_score"):
        assert f"extract_feature('{prefix}{name}', default_value=-1.0)" in config
    assert "extract_feature('source_user.core.socialgraph_counts.followed_by_count')" in config
    num = lambda: Q(rng.randint(-6, 6), rng.randint(1, 3))

    def dense(weights, bias, act):
        return lambda x: [act(sum(w * v for w, v in zip(ws, x, strict=True)) + b) for ws, b in zip(weights, bias)]
    for _ in range(500):
        clip = [num() for _ in range(2)]
        scores = [rng.choice([None, Q(rng.randint(0, 10), 10)]) for _ in range(3)]
        followers = rng.randint(0, 200)
        width, hidden = len(clip) + 7, rng.randint(1, 3)
        norm = [(num(), num(), num()) for _ in range(width)]
        first, fb = [[num() for _ in range(width)] for _ in range(hidden)], [num() for _ in range(hidden)]
        last, lb = [num() for _ in range(hidden)], num()
        model = NS(_clip_model=lambda x: x,
                   _norm_layer=lambda x: [(v - m) * g + o for v, (m, g, o) in zip(x, norm, strict=True)],
                   _first_layer=dense(first, fb, lambda z: max(z, Q(0))),
                   _classifier_layer=dense([last], [lb], lambda z: z))  # the logit, before the sigmoid
        model._get_final_feature_tensor = lambda f: scope["_get_final_feature_tensor"](model, f)
        fill = [Q(-1) if s is None else s for s in scores]
        got = scope["call"](model, {
            "media.mediaunderstanding.media_embeddings.twitter_clip_as_tensor": clip,
            prefix + "agatha_calibrated_nsfw_score": fill[0], prefix + "nsfw_text_user_score": fill[1],
            prefix + "nsfw_consumer_follower_score": fill[2],
            "source_user.core.socialgraph_counts.followed_by_count": followers})
        given = [Q(s is not None) for s in scores] + [s or Q(0) for s in scores]
        nums = [*clip, *given, followers, hidden, *(v for p in norm for v in p),
                *(v for ws, b in zip(first, fb) for v in (*ws, b)), *last, lb]
        yield f"P {show(nums)}", show(got)
    label = cut(src, "adult-content/dataset_utils.py", ["preprocess_embedding_example"],
                tf=NS(int32="i", cast=lambda x, t: int(x), math=NS(reduce_any=bool)))["preprocess_embedding_example"]
    for value in range(-3, 6):
        for positive in range(-1, 4):
            _, got = label({"labels": value, "media_embedding": None}, positive_label=positive)
            yield f"Y {show([value, positive])}", show([got])


DRIVER = r"""import MediaModels
open MediaModels
def rat (s : String) : Rat := match s.splitOn "/" with
  | [a, b] => mkRat a.toInt! b.toNat!
  | [a] => a.toInt!
  | _ => 0
def out (l : List Rat) : String := " ".intercalate (l.map fun q => s!"{q.num}/{q.den}")
def int (q : Rat) : Nat := q.num.toNat
def rowsOf : List Rat → List (List Rat × Rat)
  | a :: b :: c :: n :: r => ([a, b, c], n) :: rowsOf r
  | _ => []
def samples : List Rat → List Sample
  | p :: l :: r => ⟨p, l == 1⟩ :: samples r
  | _ => []
def split (n : Nat) : Nat → List Rat → List (List Rat) × List Rat
  | 0, l => ([], l)
  | k + 1, l => let (a, b) := split n k (l.drop n); (l.take n :: a, b)
def answer : List String → String
  | "C" :: g :: xs =>
    let n := g.toNat!
    let ts := (List.range n).map fun (i : Nat) => (i : Rat) / ((n - 1 : Nat) : Rat)
    match calibrate (samples (xs.map rat)) ts with
    | none => "none"
    | some t => out (t.flatMap fun (r, p) => [r.threshold, r.precisionAt, r.recallAt, r.fprAt, p])
  | "L" :: k :: e :: xs =>
    let rows := (rowsOf (xs.map rat)).map fun (v, n) => normalize 1 (normalize n v)
    let a := rows.take k.toNat!; let b := rows.drop k.toNat!
    out (imageLogits (rat e) a b).flatten ++ " | " ++ out (textLogits (rat e) a b).flatten
  | ["G", x] => out [gelu (fun t => t / (1 + (if t < 0 then -t else t))) (4/5) (rat x)]
  | "N" :: s :: xs => out (layerNorm (rat s) (1/1000000) (xs.map rat))
  | "A" :: xs => out [running 0 0 (xs.map rat)]
  | ["K", n, i] => out ((checkpoints (int (rat n)) (int (rat i))).map fun (k : Nat) => (k : Rat))
  | ["R", h, w, s] => let r := resized (int (rat h)) (int (rat w)) (int (rat s)); out [r.1, r.2]
  | "T" :: cs => " ".intercalate ((cleanText (cs.map fun c => Char.ofNat c.toNat!)).map fun c => toString c.toNat)
  | ["S", n, p, t] =>
    let fs := shards (int (rat p)) (int (rat t)) (List.range (int (rat n)))
    " | ".intercalate (fs.map fun f => s!"{f.1} : " ++ " ".intercalate (f.2.map toString))
  | ["W", a, b, s] =>
    let lo := int (rat a); let hi := int (rat b)
    out (((List.range (hi - lo + 1)).map (lo + ·)).filter (rowRead lo hi (int (rat s))) |>.map fun (k : Nat) => (k : Rat))
  | "P" :: xs =>
    let xs := xs.map rat; let g (i : Nat) := xs.getD i 0
    let s (i : Nat) := if g (2 + i) = 1 then some (g (5 + i)) else none
    let k := int (g 9)
    let (norm, r) := split 3 9 (xs.drop 10)
    let (hidden, r) := split 10 k r
    out [logit (norm.map fun p => (p.getD 0 0, p.getD 1 0, p.getD 2 0)) (hidden.map fun h => (h.take 9, h.getD 9 0))
      (r.take k, r.getD k 0) (finalFeatures (fun x => x * x + 1/3) (xs.take 2) ⟨s 0, s 1, s 2, int (g 8)⟩)]
  | ["Y", l, p] => out [((trainingLabel [(rat l).num] (rat p).num : Nat) : Rat)]
  | _ => "bad case"
def main : IO Unit := do
  for line in (← IO.FS.lines "cases.txt") do
    IO.println ("=" ++ answer ((line.splitOn " ").filter (· ≠ "")))
"""
GROUPS = {
    "calibrate_scores, whole table or failure": calibration_cases,
    "CLIP logits, GeLU, LayerNorm, running loss, checkpoints": clip_cases,
    "aspect_preserving_resize": image_cases,
    "clean_text": text_cases,
    "shard writer and notebook row ranges": shard_cases,
    "pnsfwmedia call and adult-content label": pnsfw_cases,
}


def run(args, cwd):
    done = subprocess.run(args, cwd=cwd, text=True, env={**os.environ, "LEAN_PATH": str(cwd)},
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    if done.returncode:
        raise SystemExit(f"{' '.join(map(str, args))} failed:\n{done.stdout[:6000]}")
    return done.stdout


def compare(name, make, src, tmp):
    here = tmp / f"g{list(GROUPS).index(name)}"
    here.mkdir()
    cases = list(make(random.Random(SEED), src))
    (here / "cases.txt").write_text("".join(c + "\n" for c, _ in cases))
    (here / "MediaModels.olean").symlink_to(tmp / "MediaModels.olean")
    (here / "Driver.lean").write_text(DRIVER)
    got = [line[1:].strip() for line in run(["lean", "--run", "Driver.lean"], here).splitlines() if line.startswith("=")]
    if len(got) != len(cases):
        raise SystemExit(f"{name}: {len(cases)} cases but {len(got)} answers")
    for (case, want), have in zip(cases, got):
        if want.strip() != have:
            raise SystemExit(f"{name}: mismatch\n  case   {case}\n  source {want}\n  Lean   {have}")
    return f"{len(cases):>6}  {name}"


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    src = load_sources(Path(sys.argv[1]).resolve())
    check_text(src)
    formulas = equalities(src)
    with TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", tmp / "MediaModels.olean", ROOT / "MediaModels.lean"], tmp)
        (tmp / "FromSource.lean").write_text(
            "import MediaModels\nopen MediaModels\nset_option linter.all false\n"
            + "\n".join(f"theorem src_{n.replace('.', '')} : {s} := {p}" for n, s, p in formulas) + "\n")
        with ThreadPoolExecutor(4) as pool:
            proofs = pool.submit(run, ["lean", "FromSource.lean"], tmp)
            groups = [pool.submit(compare, name, make, src, tmp) for name, make in GROUPS.items()]
            proofs.result()
            print(f"Proved equal to text read from the source: {len(formulas)} formulas and tables")
            print("Agreed on random inputs:")
            for g in groups:
                print(g.result())


if __name__ == "__main__":
    main()
