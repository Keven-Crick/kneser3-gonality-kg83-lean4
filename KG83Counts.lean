import KG83Katona

namespace Kneser3.KG83.Katona

private def orderedDisjoint (a b : TripleV 8) : Bool :=
  decide (tripleKey a < tripleKey b) && disj3 a b

/-- All disjoint pairs, with the smaller positional key first. -/
def pairs8 : List (TripleV 8 × TripleV 8) :=
  T8.flatMap fun a => (T8.filter (orderedDisjoint a)).map (fun b => (a, b))

theorem mem_pairs8 {a b : TripleV 8} :
    (a, b) ∈ pairs8 ↔ tripleKey a < tripleKey b ∧ disj3 a b = true := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
    have hxy := (List.mem_filter.mp hy).2
    have hxa : x = a := congrArg Prod.fst heq
    have hyb : y = b := congrArg Prod.snd heq
    subst x
    subst y
    simpa only [orderedDisjoint, Bool.and_eq_true, decide_eq_true_eq] using hxy
  · intro h
    have hab : orderedDisjoint a b = true := by
      simpa only [orderedDisjoint, Bool.and_eq_true, decide_eq_true_eq] using h
    exact List.mem_flatMap.mpr
      ⟨a, T8_full a, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨T8_full b, hab⟩, rfl⟩⟩

theorem pairs8_nodup : pairs8.Nodup := by
  rw [pairs8, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    have hfilter : (T8.filter (orderedDisjoint a)).Nodup := by
      unfold List.Nodup
      apply List.Pairwise.filter
      exact T8_nodup
    exact hfilter.imp (fun hne heq => hne (congrArg Prod.snd heq))
  · apply T8_nodup.imp
    intro a b hab x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst hxy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pairs8_length : pairs8.length = 280 := by
  decide +kernel

def singletonWeight (a : TripleV 8) : Nat :=
  if interval a then 4 else 0

def pairWeight (p : TripleV 8 × TripleV 8) : Nat :=
  if pairEligible p.1 p.2 then weight (.pair p.1 p.2) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem singletonWeight_total : totalWeight singletonWeight T8 = 32 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pairWeight_total : totalWeight pairWeight pairs8 = 320 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pairWeight_four_count : (pairs8.filter (fun p => pairWeight p == 4)).length = 68 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pairWeight_three_count : (pairs8.filter (fun p => pairWeight p == 3)).length = 16 := by
  decide +kernel

#print axioms mem_pairs8
#print axioms pairs8_nodup
#print axioms pairs8_length
#print axioms singletonWeight_total
#print axioms pairWeight_total
#print axioms pairWeight_four_count
#print axioms pairWeight_three_count

end Kneser3.KG83.Katona
