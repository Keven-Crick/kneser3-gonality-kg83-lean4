import KG83PairCharge
import KG83PathExcess
import KG83Dissociation
import KG83ScrambleExact

namespace Kneser3.KG83

private theorem edge_ne_exact {a b : TripleV 8}
    (h : (KG3 8).edge a b = true) : a ≠ b := by
  intro he
  subst b
  rw [(KG3 8).loop a] at h
  cases h

private theorem four_path_egg {a b c d : TripleV 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : (KG3 8).edge a b = true) (ebc : (KG3 8).edge b c = true)
    (ecd : (KG3 8).edge c d = true) :
    let C : Side (TripleV 8) := fun x => x = a ∨ x = b ∨ x = c ∨ x = d
    Egg (KG3 8) C ∧ size (KG3 8) C = 4 := by
  classical
  let e : EggCert (TripleV 8) := ⟨a, [(b, a), (c, b), (d, c)]⟩
  have eba := ((KG3 8).symm b a).trans eab
  have ecb := ((KG3 8).symm c b).trans ebc
  have edc := ((KG3 8).symm d c).trans ecd
  have checked : chainOK (KG3 8) [e.root] e.rest = true := by
    simp [e, chainOK, eba, ecb, edc]
  constructor
  · have eq : eggSide e = (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) := by
      funext x
      apply propext
      simp [eggSide, eggMembers, e]
    change Egg (KG3 8) (fun x => x = a ∨ x = b ∨ x = c ∨ x = d)
    rw [← eq]
    exact egg_of_cert (KG3 8) e checked
  · have split (x : TripleV 8) :
        bit (x = a ∨ x = b ∨ x = c ∨ x = d) =
          bit (x = a) + (bit (x = b) + (bit (x = c) + bit (x = d))) := by
      by_cases ha : x = a
      · subst x
        simp [hab, hac, had]
      by_cases hb : x = b
      · subst x
        simp [ha, hbc, hbd]
      by_cases hc : x = c
      · subst x
        simp [ha, hb, hcd]
      simp [ha, hb, hc]
    have pick (x : TripleV 8) : tot (KG3 8).vs (fun y => bit (y = x)) = 1 :=
      single x (KG3 8).nodup ((KG3 8).full x)
    change tot (KG3 8).vs (fun x => bit (x = a ∨ x = b ∨ x = c ∨ x = d)) = 4
    simp only [split, tadd, pick]
    decide

private theorem no_rank_one_degree_le_34 (D : Divisor (TripleV 8))
    (hD : Effective D) (hR : RankOne (KG3 8) D)
    (hdeg : deg (KG3 8) D ≤ 34) : False := by
  classical
  obtain ⟨f, hE, hdegree, hRank, hsmall⟩ := exists_no_small_legal_firing D hD hR hdeg
  let E := fire (KG3 8) D f
  let U : Side (TripleV 8) := fun x => E x = 0
  have hdegE : deg (KG3 8) E ≤ 34 := by
    change deg (KG3 8) (fire (KG3 8) D f) ≤ 34
    rwa [hdegree]
  obtain ⟨hmax, hupper⟩ := zero_degree_and_count E hE hRank hdegE hsmall
  have hlower : 22 ≤ size (KG3 8) U := zeroCount_ge_22 E hE hdegE
  have hfork : ∃ b a c, sideNeighbor U b a ∧ sideNeighbor U b c ∧ a ≠ c := by
    apply Classical.byContradiction
    intro hn
    have hdelta : DeltaLe1 U := by
      intro b a c hb ha hc eba ebc
      apply Classical.byContradiction
      intro hac
      exact hn ⟨b, a, c, ⟨hb, ha, eba⟩, ⟨hb, hc, ebc⟩, hac⟩
    have hbound := Katona.dissociation U hdelta
    omega
  obtain ⟨b, a, c, hba, hbc, hac⟩ := hfork
  have eab := ((KG3 8).symm a b).trans hba.2.2
  have ebc := hbc.2.2
  have hab := edge_ne_exact eab
  have nbc := edge_ne_exact ebc

  have noFour {w x y z : TripleV 8}
      (hw : U w) (hx : U x) (hy : U y) (hz : U z)
      (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (ewx : (KG3 8).edge w x = true) (exy : (KG3 8).edge x y = true)
      (eyz : (KG3 8).edge y z = true) : False := by
    let C : Side (TripleV 8) := fun v => v = w ∨ v = x ∨ v = y ∨ v = z
    have hC : Egg (KG3 8) C ∧ size (KG3 8) C = 4 :=
      four_path_egg hwx hwy hwz hxy hxz hyz ewx exy eyz
    have hzero : ∀ v, C v → E v = 0 := by
      intro v hv
      change v = w ∨ v = x ∨ v = y ∨ v = z at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hw
      · exact hx
      · exact hy
      · exact hz
    have h26 := zeroCount_ge_26_of_four_path E hE hRank hdegE hsmall
      hwx hwy hwz hxy hxz hyz ewx exy eyz C rfl hC.1 hC.2 hzero
    omega

  have nonedge {x y : TripleV 8} (h : (KG3 8).edge x y = true → False) :
      (KG3 8).edge x y = false := by
    cases he : (KG3 8).edge x y
    · rfl
    · exact (h he).elim
  have path : Root3 U a b c := by
    refine ⟨hab, hac, nbc, ⟨hba.2.1, hba.1, eab⟩, hbc,
      common_neighbor_nonedge hba.2.2 ebc, ?_⟩
    intro d hd had hbd hcd
    refine ⟨nonedge ?_, nonedge ?_, nonedge ?_⟩
    · intro ead
      have ecb := ((KG3 8).symm c b).trans ebc
      exact noFour hbc.2.1 hba.1 hba.2.1 hd nbc.symm hac.symm hcd
        hab.symm hbd had ecb hba.2.2 ead
    · intro ebd
      exact hmax hba hbc ⟨hba.1, hd, ebd⟩ hac had hcd
    · intro ecd
      exact noFour hba.2.1 hba.1 hbc.2.1 hd hab hac had nbc hbd hcd eab ebc ecd

  obtain ⟨p, ha, hb, hc⟩ := root3_canonicalPath path
  rcases hc with hc | hc
  · have moved := (root3_moveSide_iff p U a b c).mpr path
    rw [ha, hb, hc] at moved
    have deg2 := (maxDegreeTwo_moveSide_iff p U).mpr hmax
    have hbound := oneOverlap (moveSide p U) deg2 moved
    rw [size_moveSide p U] at hbound
    omega
  · exact no_two_overlap_zero E hE hRank hdegE hsmall path p ha hb hc

theorem gonalityExact8 : dgon (KG3 8) = 35 := by
  have hupper := kg83_upper_35
  obtain ⟨D, hD, hR, hdeg⟩ := (gon_min (KG3 8)).1
  by_cases h : dgon (KG3 8) ≤ 34
  · exact (no_rank_one_degree_le_34 D hD hR (by omega)).elim
  · omega

theorem separation8 : sn (KG3 8) < dgon (KG3 8) := by
  rw [scrambleExact8, gonalityExact8]
  decide

#print axioms gonalityExact8
#print axioms separation8

end Kneser3.KG83
