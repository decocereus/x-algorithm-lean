import HydrationProof.Syntax

/-!
What `HydrationProof.parseItem` refuses, and what it accepts next to it.

Each refused text is read by `readItem`, and `eval` would give most of them a wrong meaning.
`checks/Hydration.py` compiles five of them with rustc and sees another result than `eval` gives.
The kernel runs the parser on each text.
-/
namespace HydrationProof.Refused
set_option maxRecDepth 100000

/-- The grammar reads `s`, and the rules refuse it. -/
def refused (s : String) : Bool := (readItem s).isSome && (parseItem s).isNone
def accepted (s : String) : Bool := (parseItem s).isSome

/-- Without `.await` nothing is stored in the cache. -/
theorem future_dropped :
    refused "async fn f(&self, k: K, v: V) { self.cache_store().insert(k, v); }" ∧
    accepted "async fn f(&self, k: K, v: V) { self.cache_store().insert(k, v).await; }" := by decide +kernel

/-- A future that is kept may run later, or never. -/
theorem future_stored :
    refused "async fn f(&self, k: K, v: V) -> V { let a = self.cache_store().insert(k, v); let b = self.cache_store().get(&k).await; a.await; b }" ∧
    refused "async fn f(&self, k: K) { let a = async move { self.cache_store().get(&k).await }; }" ∧
    refused "async fn f(&self, ks: Vec<K>) { let a = ks.iter().map(|k| self.cache_store().get(k)); let b = join_all(a).await; }" := by
  decide +kernel

/-- The closures of the first text never run. -/
theorem iterator_unused :
    refused "fn f(&self, hs: Vec<H>) { let a = hs.iter().map(|h| h.enable()); }" ∧
    refused "fn f(&self, hs: Vec<H>) { let a = hs.iter().map(|h| h.enable()).clone(); }" ∧
    accepted "fn f(&self, hs: Vec<H>) { let a: Vec<bool> = hs.iter().map(|h| h.enable()).collect(); }" := by decide +kernel

/-- Futures are joined by the next statement or not at all. -/
theorem joined_later :
    refused "async fn f(&self, hs: Vec<H>, q: &Q) -> Vec<V> { let a = hs.iter().map(|h| h.run(q)); let b = self.name(); let c = join_all(a).await; c }" ∧
    accepted "async fn f(&self, hs: Vec<H>, q: &Q) -> Vec<V> { let a = hs.iter().map(|h| h.run(q)); let c = join_all(a).await; c }" := by
  decide +kernel

/-- Rust calls both closures for one item before it goes to the next. -/
theorem closures_interleave :
    refused "fn f(&self, hs: Vec<H>) { let a: Vec<V> = hs.iter().filter(|h| h.enable()).map(|h| h.update()).collect(); }" ∧
    refused "fn f(&self, hs: Vec<H>) { for h in hs.iter().filter(|h| h.enable()) { h.update(); } }" ∧
    accepted "fn f(&self, hs: Vec<H>) { let a: Vec<usize> = hs.iter().enumerate().filter(|(_, h)| h.enable()).map(|(i, _)| i).collect(); }" := by
  decide +kernel

theorem closure_writes :
    refused "fn f(v: Vec<X>) -> usize { let mut n = 0usize; let a: Vec<usize> = v.iter().map(|x| { n += 1; n }).collect(); n }" ∧
    refused "fn f(v: Vec<X>) { let mut w = Vec::new(); v.unwrap_or_else(|| { w.push(1usize); w }) }" := by decide +kernel

/-- A set drops repeated values, a sum may be of another type, and `unwrap_or_default` may give a number. -/
theorem type_of_result :
    refused "fn f(v: Vec<X>) -> usize { let s: HashSet<X> = v.into_iter().collect(); s.len() }" ∧
    refused "fn f(v: Vec<X>) -> usize { v.into_iter().collect::<HashSet<X>>().len() }" ∧
    refused "fn f(v: Vec<X>) -> usize { let s = v.into_iter().collect(); s.len() }" ∧
    refused "fn f(v: Vec<u8>) -> u8 { v.into_iter().sum::<u8>() }" ∧
    refused "fn f(v: Vec<X>) -> X { let mut i = v.into_iter(); let mut x = i.next().unwrap_or_default(); x }" ∧
    refused "fn f(a: u8, b: u8) -> u8 { a + b }" ∧
    accepted "fn f(v: Vec<X>) -> usize { let s: Vec<X> = v.into_iter().collect(); s.len() }" ∧
    accepted "fn f(a: usize, b: usize) -> usize { a + b }" := by decide +kernel

/-- `eval` does not look at the fields of a struct. -/
theorem struct_fields :
    refused "fn f(mut v: Vec<usize>) -> usize { let c = CallContext { deadline: v.push(1) }; v.len() }" ∧
    refused "fn f(mut v: Vec<usize>) -> usize { let c = Other { deadline: current_deadline() }; v.len() }" ∧
    accepted "fn f(mut v: Vec<usize>) -> usize { let c = CallContext { deadline: current_deadline() }; v.len() }" := by
  decide +kernel

/-- `eval` calls the closure once. Rust calls it for each new item. -/
theorem filled_once :
    refused "fn f(mut v: Vec<X>) -> Vec<X> { v.resize_with(3usize, || None); v }" := by decide +kernel

/-- A log line and a statistics call have no effect in `eval`. A `&mut` goes only to a method that writes it back. -/
theorem lent :
    refused "fn f(mut v: Vec<X>) -> Vec<X> { warn!(\"{}\", v.next()); v }" ∧
    refused "fn f(mut v: Vec<X>) -> Vec<X> { stat_cache(&mut v); v }" ∧
    refused "fn f(mut v: Vec<X>) -> Vec<X> { let r = &mut v; v }" ∧
    refused "fn f<'a>(v: &'a mut Vec<X>) -> &'a mut Vec<X> { v }" ∧
    refused "fn f(v: Option<&mut Vec<X>>) { }" ∧
    accepted "fn f(&self, mut v: Vec<X>) -> Vec<X> { warn!(\"{}\", v.len()); self.update(&mut v); v }" := by decide +kernel

theorem hidden_name :
    refused "async fn f(join_all: F, x: Vec<X>) { let a = join_all(x).await; }" ∧
    refused "fn f(v: Vec<X>, n: usize) -> Vec<X> { let checked_len = v; checked_len(v, n) }" ∧
    accepted "fn f(v: Vec<X>, n: usize) -> Vec<X> { checked_len(v, n) }" := by decide +kernel

end HydrationProof.Refused
