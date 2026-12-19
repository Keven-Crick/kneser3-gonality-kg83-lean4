import KG83

namespace Kneser3.KG83

private def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => allSublists xs ++ (allSublists xs).map (List.cons x)

private theorem filter_mem_allSublists {α : Type} (keep : α → Bool) (xs : List α) :
    xs.filter keep ∈ allSublists xs := by
  induction xs with
  | nil => exact List.mem_cons.mpr (Or.inl rfl)
  | cons x xs ih =>
    rw [allSublists, List.mem_append]
    by_cases hx : keep x = true
    · have he : (x :: xs).filter keep = x :: xs.filter keep := by
        simp [hx]
      rw [he]
      exact Or.inr (List.mem_map.mpr ⟨xs.filter keep, ih, rfl⟩)
    · have he : (x :: xs).filter keep = xs.filter keep := by
        simp [hx]
      rw [he]
      exact Or.inl ih

theorem familyList (P : Side (TripleV 8) → Prop) :
    ∃ S : List (Side (TripleV 8)), ∀ C, C ∈ S ↔ P C := by
  classical
  let asSide (xs : List (TripleV 8)) : Side (TripleV 8) := fun x => x ∈ xs
  let sides := (allSublists T8).map asSide
  have covers (C : Side (TripleV 8)) : C ∈ sides := by
    let keep (x : TripleV 8) : Bool := decide (C x)
    apply List.mem_map.mpr
    refine ⟨T8.filter keep, filter_mem_allSublists keep T8, ?_⟩
    funext x
    apply propext
    change x ∈ T8.filter keep ↔ C x
    simp [List.mem_filter, keep, T8_full x]
  refine ⟨sides.filter (fun C => decide (P C)), ?_⟩
  intro C
  simp [List.mem_filter, covers C]

theorem badShore (S : List (Side (TripleV 8))) (A C : Side (TripleV 8))
    (hc : C ∈ S) (hin : inside C A) (ho : orderGE (KG3 8) S 35)
    (hs : size (KG3 8) A ≤ 28) : 35 ≤ cut (KG3 8) A := by
  classical
  have miss : ¬ Hits S A := by
    intro hit
    have h := ho.1 A hit
    omega
  have other : ∃ B ∈ S, inside B (outside A) := by
    apply Classical.byContradiction
    intro h
    apply miss
    intro B hB
    apply Classical.byContradiction
    intro hm
    exact h ⟨B, hB, fun x hx hA => hm ⟨x, hx, hA⟩⟩
  exact ho.2 A ⟨⟨C, hc, hin⟩, other⟩

end Kneser3.KG83
