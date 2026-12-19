import KG83Decompose

namespace Kneser3.KG83.Katona

def componentEligible : Object → Bool
  | .singleton a => interval a
  | .pair a b => pairEligible a b

/-- The components contributing to the fixed-cycle weight. -/
noncomputable def selectedObjects (U : Side (TripleV 8)) : List Object :=
  (components U).filter componentEligible

theorem selectedObjects_sublist_components (U : Side (TripleV 8)) :
    (selectedObjects U).Sublist (components U) :=
  List.filter_sublist

private theorem selectedObjects_eq (U : Side (TripleV 8)) :
    selectedObjects U =
      ((singles U).filter interval).map Object.singleton ++
        ((selectedPairs U).filter (fun p => pairEligible p.1 p.2)).map
          (fun p => Object.pair p.1 p.2) := by
  simp only [selectedObjects, components, List.filter_append, List.filter_map,
    Function.comp_def, componentEligible]

private theorem pairEligible_orderedDisjoint {a b : TripleV 8}
    (h : pairEligible a b = true) :
    (decide (tripleKey a < tripleKey b) && disj3 a b) = true := by
  have he : decide (tripleKey a < tripleKey b) = true ∧ separated a b = true :=
    Bool.and_eq_true_iff.mp h
  have hd : disj3 a b = true := by
    have hs := he.2
    rcases a with ⟨⟨x, y, z⟩, ha⟩
    change (disj3 ⟨(x, y, z), ha⟩ b && _) = true at hs
    exact (Bool.and_eq_true_iff.mp hs).1
  exact Bool.and_eq_true_iff.mpr ⟨he.1, hd⟩

private theorem eligible_pairs8_eq :
    ((pairs8.filter (fun p => pairEligible p.1 p.2)).map
      (fun p => Object.pair p.1 p.2)) =
        T8.flatMap (fun a => (T8.filter (pairEligible a)).map (Object.pair a)) := by
  simp only [pairs8, List.filter_flatMap, List.filter_map, List.filter_filter,
    List.map_flatMap, List.map_map, Function.comp_def]
  apply congrArg (fun rows : TripleV 8 → List Object => T8.flatMap rows)
  funext a
  apply congrArg (fun row : List (TripleV 8) => row.map (Object.pair a))
  apply congrArg (fun p : TripleV 8 → Bool => T8.filter p)
  funext b
  change (pairEligible a b && (decide (tripleKey a < tripleKey b) && disj3 a b)) =
    pairEligible a b
  cases h : pairEligible a b with
  | false => rfl
  | true => exact congrArg (fun b => true && b) (pairEligible_orderedDisjoint h)

theorem selectedObjects_sublist (U : Side (TripleV 8)) :
    (selectedObjects U).Sublist objects := by
  rw [selectedObjects_eq, objects, ← eligible_pairs8_eq]
  exact (((singles_sublist U).filter interval).map Object.singleton).append
    (((selectedPairs_sublist U).filter (fun p => pairEligible p.1 p.2)).map
      (fun p => Object.pair p.1 p.2))

theorem selectedObjects_pairwise_compatible {U : Side (TripleV 8)} (hU : DeltaLe1 U) :
    (selectedObjects U).Pairwise (fun c d => compatible c d = true) :=
  (components_pairwise_compatible hU).sublist (selectedObjects_sublist_components U)

private theorem totalWeight_append {α : Type} (f : α → Nat) (xs ys : List α) :
    totalWeight f (xs ++ ys) = totalWeight f xs + totalWeight f ys := by
  induction xs with
  | nil => simp [totalWeight]
  | cons x xs ih => simp [totalWeight, ih, Nat.add_assoc]

private theorem totalWeight_filter_map {α β : Type} (f : β → Nat) (g : α → β)
    (keep : α → Bool) (xs : List α) :
    totalWeight (fun x => if keep x then f (g x) else 0) xs =
      totalWeight f ((xs.filter keep).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [List.filter_cons, totalWeight, h, ih]

theorem selectedObjects_weight (U : Side (TripleV 8)) :
    totalWeight singletonWeight (singles U) + totalWeight pairWeight (selectedPairs U) =
      totalWeight weight (selectedObjects U) := by
  rw [selectedObjects_eq, totalWeight_append]
  have hs := totalWeight_filter_map weight Object.singleton interval (singles U)
  have hp := totalWeight_filter_map weight
    (fun p : TripleV 8 × TripleV 8 => Object.pair p.1 p.2)
    (fun p => pairEligible p.1 p.2) (selectedPairs U)
  change totalWeight singletonWeight (singles U) = _ at hs
  change totalWeight pairWeight (selectedPairs U) = _ at hp
  rw [hs, hp]

theorem selectedWeight_le_twelve {U : Side (TripleV 8)} (hU : DeltaLe1 U) :
    totalWeight singletonWeight (singles U) + totalWeight pairWeight (selectedPairs U) ≤ 12 := by
  rw [selectedObjects_weight]
  exact fixedCycle_bound (selectedObjects_sublist U) (selectedObjects_pairwise_compatible hU)

#print axioms componentEligible
#print axioms selectedObjects
#print axioms selectedObjects_sublist_components
#print axioms selectedObjects_sublist
#print axioms selectedObjects_pairwise_compatible
#print axioms selectedObjects_weight
#print axioms selectedWeight_le_twelve

end Kneser3.KG83.Katona
