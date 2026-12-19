import KG83Trees
import KG83Mantel
import KG83Family
import KG83SnUpper

namespace Kneser3.KG83

/-- The order bound on a side containing an induced tree on four vertices. -/
theorem treeShore (C A : Side (TripleV 8)) (hc : treeFour C) (sub : inside C A)
    (small : size (KG3 8) A ≤ 28) : 34 ≤ cut (KG3 8) A := by
  have low := Int.le_trans (Int.le_of_eq hc.2.1.symm) (size_mono sub)
  have regular := cut_plus_twoE (n := 8) (by decide) A
  rw [show choose3 (8-3) = 10 by decide] at regular
  by_cases four : size (KG3 8) A = 4
  · have eq : A = C := funext (fun z => propext
      (side_eq_of_sub_eq_size (KG3 8) sub (hc.2.1.trans four.symm) z))
    have he : twoE (KG3 8) A = 6 := by rw [eq]; exact hc.2.2
    omega
  by_cases five : size (KG3 8) A = 5
  · have := fiveMantel A five
    omega
  have hs := shore_mono 6 (size (KG3 8) A) (by omega) (by omega)
  have := spectral8 A
  omega

theorem treeEggCut (S : List (Side (TripleV 8))) (allTrees : ∀ C ∈ S, treeFour C) :
    eggGE (KG3 8) S 34 := by
  intro A ⟨⟨C,hC,hsub⟩,⟨D,hD,hout⟩⟩
  by_cases small : size (KG3 8) A ≤ 28
  · exact treeShore C A (allTrees C hC) hsub small
  · have total := size_total A
    have bound := treeShore D (outside A) (allTrees D hD) hout (by omega)
    rwa [cut_out] at bound

/-- M2 must supply precisely this combinatorial hitting premise. -/
def TreeForcing : Prop := ∀ U : Side (TripleV 8), 23 ≤ size (KG3 8) U →
  ∃ C, treeFour C ∧ inside C U

theorem sn34_of_forcing (h : TreeForcing) : sn (KG3 8) = 34 := by
  obtain ⟨S,hs⟩ := familyList treeFour
  have allTrees : ∀ C ∈ S, treeFour C := fun C hc => (hs C).mp hc
  have valid : Scramble (KG3 8) S := fun C hc => (allTrees C hc).1
  have hit : hitGE (KG3 8) S 34 := by
    intro A ha
    apply Classical.byContradiction
    intro bad
    have total := size_total A
    obtain ⟨C,hc,sub⟩ := h (outside A) (by omega)
    obtain ⟨x,hx,ax⟩ := ha C ((hs C).mpr hc)
    exact sub x hx ax
  exact Int.le_antisymm kg83_sn_le_34 (lower_of_scramble S 34 valid hit (treeEggCut S allTrees))
end Kneser3.KG83
