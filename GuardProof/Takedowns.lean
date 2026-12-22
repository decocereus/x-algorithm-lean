import GuardProof.LabelSets

/-! # Takedowns, media limits and country lists -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000

theorem str_enc : ∀ a b : String, same (.str a) (.str b) = some (a == b) := fun _ _ => rfl

theorem worldwide_code (n : Nat) (s : String) :
    (G (n + 3)).call "is_worldwide_code" [.str s] = some (.bool (worldwide s)) := by krfl
theorem legal_country (n : Nat) (r : TakedownReason) :
    (G (n + 3)).call "legal_takedown_country" [takedownV r] = some (optV .str (legalCountry r)) := by
  cases r with
  | LegalRequest cc =>
    have e : ∀ b, b = sameCode cc "xy" → (G (n + 3)).call "legal_takedown_country" [takedownV (.LegalRequest cc)] =
        some (optV .str (if b then none else some cc)) := by
      intro b h
      rw [call_eq (n + 2) _ (r := Src.legalTakedownCountry.code) (by krfl), Src.legalTakedownCountry.code_eq, takedownV]
      have c : (G (n + 2)).const "WORLDWIDE_COPYRIGHT_COUNTRY_CODE" = some (.str "xy") := by krfl
      simp only [takedownName]
      rust
      rw [c]; rust; rw [← h]
      cases b <;> rust <;> rfl
    simpa [legalCountry] using e _ rfl
  | _ => krfl
theorem local_country (n : Nat) (r : TakedownReason) :
    (G (n + 4)).call "local_laws_takedown_country" [takedownV r] = some (optV .str (localLawsCountry r)) := by
  cases r with
  | BystanderReport cc =>
    have e := worldwide_code n cc
    rw [call_eq (n + 3) _ (r := Src.localLawsTakedownCountry.code) (by krfl), Src.localLawsTakedownCountry.code_eq, takedownV]
    simp only [takedownName]
    rust
    rw [e, localLawsCountry]
    cases worldwide cc <;> rust <;> rfl
  | _ => krfl

theorem takedown_in (n : Nat) (t : Tweet) (c : Option String) (g : String) (f : TakedownReason → Option String)
    (h : ∀ r, (G (n + 4)).call g [takedownV r] = some (optV .str (f r))) :
    (G (n + 5)).call "TweetFeatures::takedown_in" [tweetV t, optV .str c, .fn g] =
      some (.bool (takedownIn c f t.takedowns)) := by
  rw [call_eq (n + 4) _ (r := Src.tweetFeaturesTakedownIn.code) (by krfl), Src.tweetFeaturesTakedownIn.code_eq, tweetV]
  rust
  rw [filterMap_enc _ takedownV .str f _ fun r _ => h r]
  rust
  rw [anyOf_enc _ .str (fun s => worldwide s || c.any (sameCode s))]
  · rfl
  · intro s _
    rw [worldwide_code (n + 1)]
    cases c <;> krfl
theorem legal_takedown (n : Nat) (t : Tweet) (c : Option String) :
    (G (n + 6)).call "TweetFeatures::legal_takedown_in" [tweetV t, optV .str c] = some (.bool (t.legalTakedown c)) := by
  rw [call_eq (n + 5) _ (r := Src.tweetFeaturesLegalTakedownIn.code) (by krfl)]
  exact through (f := "TweetFeatures::takedown_in") (us := [tweetV t, optV .str c, .fn "legal_takedown_country"])
    (fun h => by krfl) (takedown_in n t c _ _ (legal_country (n + 1))) (by krfl)
theorem local_takedown (n : Nat) (t : Tweet) (c : Option String) :
    (G (n + 6)).call "TweetFeatures::local_laws_takedown_in" [tweetV t, optV .str c] = some (.bool (t.localLaws c)) := by
  rw [call_eq (n + 5) _ (r := Src.tweetFeaturesLocalLawsTakedownIn.code) (by krfl)]
  exact through (f := "TweetFeatures::takedown_in") (us := [tweetV t, optV .str c, .fn "local_laws_takedown_country"])
    (fun h => by krfl) (takedown_in n t c _ _ (local_country n)) (by krfl)
theorem geo_restricted (n : Nat) (t : Tweet) (c : Option String) :
    (G (n + 3)).call "TweetFeatures::media_restricted_in" [tweetV t, optV .str c] = some (.bool (t.geoRestricted c)) := by
  have x : (G (n + 2)).const "WORLDWIDE_COUNTRY_CODE" = some (.str "xx") := by krfl
  have y : (optV Val.str c) = .opt (c.map .str) := rfl
  have z : (c.map Val.str).getD (.str "xx") = .str (c.getD "xx") := by cases c <;> rfl
  rw [call_eq (n + 2) _ (r := Src.tweetFeaturesMediaRestrictedIn.code) (by krfl),
    Src.tweetFeaturesMediaRestrictedIn.code_eq, tweetV, y]
  rust
  rw [x]; rust
  rw [z]
  rw [anyOf_enc _ .str (sameCode · (c.getD "xx")) t.geoAllow (fun s _ => by krfl),
    anyOf_enc _ .str (sameCode · (c.getD "xx")) t.geoDeny (fun s _ => by krfl), List.isEmpty_map]
  rfl

/-! ## Country lists of a conversation -/

def regionV (r : String × List String) : Val := .tup [.str r.1, .list (r.2.map .str)]
theorem regions_const (n : Nat) : (G (n + 1)).const "REGIONS" = some (.list (regions.map regionV)) := by krfl
theorem allows_country (n : Nat) (codes : List String) (country : String) :
    (G (n + 3)).call "allows_country" [.list (codes.map .str), .str country] = some (.bool (allowsCountry codes country)) := by
  rw [call_eq (n + 2) _ (r := Src.allowsCountry.code) (by krfl), Src.allowsCountry.code_eq]
  rust
  rw [anyOf_enc _ .str (fun code => match regions.find? (sameCode ·.1 code) with
    | some (_, cs) => cs.any (sameCode · country)
    | none => sameCode code country)]
  · rfl
  · intro code _
    rw [regions_const (n + 1)]
    rust
    rw [findOf_enc _ regionV (sameCode ·.1 code) regions (fun r _ => by krfl)]
    cases regions.find? (sameCode ·.1 code) with
    | none => krfl
    | some r =>
      obtain ⟨r, cs⟩ := r
      simp only [Option.map_some, regionV]
      rust
      rw [anyOf_enc _ .str (sameCode · country) cs (fun s _ => by krfl)]
      rfl

/-! ## The time in a post number -/

/-- `tweet_timestamp_ms` with other constants. -/
def stampCode (epoch shift : Nat) : Bridge.Rs :=
  .fn "tweet_timestamp_ms" (.cons (.param (.var "tweet_id") (.ty "u64" .nil)) .nil) (.ty "u64" .nil) (.blk
    (.cons (.letS (.var "SNOWFLAKE_EPOCH_MS") (.ty "const" (.cons (.ty "u64" .nil) .nil)) (.int epoch "") .nil)
    (.cons (.letS (.var "SNOWFLAKE_TIMESTAMP_SHIFT") (.ty "const" (.cons (.ty "u32" .nil) .nil)) (.int shift "") .nil)
    (.cons (.bin "+" (.bin ">>" (.var "tweet_id") (.path "SNOWFLAKE_TIMESTAMP_SHIFT")) (.path "SNOWFLAKE_EPOCH_MS"))
      .nil))))
theorem run_stamp (S : Sem) (epoch id : Nat) :
    runFn S (stampCode epoch 22) [.int id] = if id >>> 22 + epoch < 2 ^ 64 then some (.int (id >>> 22 + epoch)) else none := by
  refine Eq.trans (b := ((((u64 (id >>> 22 + epoch)).map (fun v => Out.go v [("SNOWFLAKE_TIMESTAMP_SHIFT", .int 22),
    ("SNOWFLAKE_EPOCH_MS", .int epoch), ("tweet_id", .int id)])).map (Out.pop 1)).map result)) (by krfl) ?_
  rw [u64]; split <;> rfl
/-- The addition stays below 2^64 for every `u64`. -/
theorem timestamp (n id : Nat) (h : id < 2 ^ 64) :
    (G (n + 1)).call "tweet_timestamp_ms" [.int id] = some (.int (timestampMs id)) := by
  have e : id >>> 22 = id / 2 ^ 22 := Nat.shiftRight_eq_div_pow ..
  have b : id >>> 22 + 1288834974657 < 2 ^ 64 := by omega
  have c : Src.tweetTimestampMs.code = stampCode 1288834974657 22 := by krfl
  rw [call_eq n _ (r := Src.tweetTimestampMs.code) (by krfl), c, run_stamp, ite_eq_left b, e, timestampMs]
end GuardProof
