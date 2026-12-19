import KG83

/-!
The fixed-order part of the modified Katona argument for KG(8,3).
Weights are scaled by 12. The averaging over cyclic orders is separate.
-/

namespace Kneser3.KG83.Katona

section Checker

variable {α : Type}

/-- Weight of a selected list, with no side conditions on the vertex weights. -/
def totalWeight (weight : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => weight x + totalWeight weight xs

/--
Check both choices at the head of the candidate list. Inclusion keeps only
compatible candidates. The accumulated weight is checked before branching.
Fuel bounds the scan depth; running out with candidates left fails closed.
-/
def check (weight : α → Nat) (compatible : α → α → Bool) (limit : Nat) :
    Nat → Nat → List α → Bool
  | _, acc, [] => decide (acc ≤ limit)
  | 0, _, _ :: _ => false
  | fuel + 1, acc, x :: xs =>
    decide (acc ≤ limit) &&
      (check weight compatible limit fuel (acc + weight x) (xs.filter (compatible x)) &&
       check weight compatible limit fuel acc xs)

private theorem filter_sublist_of_all {p : α → Bool} {chosen candidates : List α}
    (hsub : chosen.Sublist candidates) (hall : ∀ x ∈ chosen, p x = true) :
    chosen.Sublist (candidates.filter p) := by
  induction hsub with
  | slnil => exact .slnil
  | cons x hsub ih =>
    have h := ih hall
    by_cases hp : p x = true
    · simpa [List.filter_cons, hp] using (List.Sublist.cons x h)
    · simpa [List.filter_cons, hp] using h
  | cons_cons x hsub ih =>
    have hp : p x = true := hall x (by simp)
    have h := ih (fun y hy => hall y (by simp [hy]))
    simpa [List.filter_cons, hp] using (List.Sublist.cons_cons x h)

/-- Every compatible sublist of an accepted state stays within the limit. -/
theorem check_sound (weight : α → Nat) (compatible : α → α → Bool) (limit : Nat)
    {fuel acc : Nat} {candidates chosen : List α}
    (hcheck : check weight compatible limit fuel acc candidates = true)
    (hsub : chosen.Sublist candidates)
    (hpair : chosen.Pairwise (fun x y => compatible x y = true)) :
    acc + totalWeight weight chosen ≤ limit := by
  induction fuel generalizing acc candidates chosen with
  | zero =>
    cases hsub with
    | slnil => simpa [check, totalWeight] using hcheck
    | cons x h => simp [check] at hcheck
    | cons_cons x h => simp [check] at hcheck
  | succ fuel ih =>
    cases hsub with
    | slnil => simpa [check, totalWeight] using hcheck
    | cons x h =>
      simp only [check, Bool.and_eq_true] at hcheck
      exact ih hcheck.2.2 h hpair
    | cons_cons x h =>
      simp only [check, Bool.and_eq_true] at hcheck
      rw [List.pairwise_cons] at hpair
      have hfiltered := filter_sublist_of_all h hpair.1
      have hbound := ih hcheck.2.1 hfiltered hpair.2
      simpa only [totalWeight, Nat.add_assoc] using hbound

end Checker

/-- Triples are represented in increasing positional order by KG83. -/
inductive Object where
  | singleton (triple : TripleV 8)
  | pair (left right : TripleV 8)

/-- An interval of three consecutive positions on the cycle 0, 1, ..., 7. -/
def interval (triple : TripleV 8) : Bool :=
  let (a, b, c) := triple.val
  (b.val == a.val + 1 && c.val == b.val + 1) ||
    (a.val == 0 && c.val == 7 && (b.val == 1 || b.val == 6))

/-- The open forward arc from a to b. Its endpoints are distinct. -/
private def inGap (a b x : Fin 8) : Bool :=
  if a.val < b.val then
    decide (a.val < x.val) && decide (x.val < b.val)
  else
    decide (a.val < x.val) || decide (x.val < b.val)

private def inGapAll (a b : Fin 8) (triple : TripleV 8) : Bool :=
  let (x, y, z) := triple.val
  inGap a b x && inGap a b y && inGap a b z

/--
A separated pair is disjoint and one triple lies wholly in one gap between
consecutive points of the other. The cyclic word restricted to the six points
of such a pair has exactly two transitions between its two labels.
-/
def separated (left right : TripleV 8) : Bool :=
  let (a, b, c) := left.val
  disj3 left right &&
    (inGapAll a b right || inGapAll b c right || inGapAll c a right)

/-- Positional lexicographic key, interpreted as three digits in base eight. -/
def tripleKey (triple : TripleV 8) : Nat :=
  let (a, b, c) := triple.val
  64 * a.val + 8 * b.val + c.val

/-- Use the increasing key order to give each unordered pair one orientation. -/
def pairEligible (a b : TripleV 8) : Bool :=
  decide (tripleKey a < tripleKey b) && separated a b

def objects : List Object :=
  ((T8.filter interval).map Object.singleton) ++
    (T8.flatMap fun a => (T8.filter (pairEligible a)).map (Object.pair a))

def weight : Object → Nat
  | .singleton _ => 4
  | .pair a b => if interval a || interval b then 4 else 3

private def meet (a b : TripleV 8) : Bool := !disj3 a b

/-- Every triple in the first object meets every triple in the second object. -/
def compatible : Object → Object → Bool
  | .singleton a, .singleton b => meet a b
  | .singleton a, .pair b c => meet a b && meet a c
  | .pair a b, .singleton c => meet a c && meet b c
  | .pair a b, .pair c d => meet a c && meet a d && meet b c && meet b d

theorem interval_count : (T8.filter interval).length = 8 := by
  decide +kernel

theorem pair_count :
    (T8.flatMap fun a => (T8.filter (pairEligible a)).map (Object.pair a)).length = 84 := by
  decide +kernel

theorem singleton_mem_objects {a : TripleV 8} (h : interval a = true) :
    Object.singleton a ∈ objects := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨T8_full a, h⟩, rfl⟩

theorem pair_mem_objects {a b : TripleV 8} (h : pairEligible a b = true) :
    Object.pair a b ∈ objects := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr
    ⟨a, T8_full a, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨T8_full b, h⟩, rfl⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fixedCycle_check : check weight compatible 12 92 0 objects = true := by
  decide +kernel

/-- The modified Katona bound for a subfamily in the canonical enumeration order. -/
theorem fixedCycle_bound {family : List Object}
    (hsub : family.Sublist objects)
    (hpair : family.Pairwise (fun x y => compatible x y = true)) :
    totalWeight weight family ≤ 12 := by
  simpa only [Nat.zero_add] using check_sound weight compatible 12 fixedCycle_check hsub hpair

end Kneser3.KG83.Katona
