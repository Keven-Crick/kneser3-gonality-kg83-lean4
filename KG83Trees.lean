import KG83

namespace Kneser3.KG83

def treeFour (C : Side (TripleV 8)) : Prop :=
  Egg (KG3 8) C ∧ size (KG3 8) C = 4 ∧ twoE (KG3 8) C = 6

private theorem tot_four (G : Graph V) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : V → Int) :
    tot G.vs (fun x => bit (x = a ∨ x = b ∨ x = c ∨ x = d) * f x) =
      f a + (f b + (f c + f d)) := by
  have split (x : V) :
      bit (x = a ∨ x = b ∨ x = c ∨ x = d) * f x =
        bit (x = a) * f x + (bit (x = b) * f x +
          (bit (x = c) * f x + bit (x = d) * f x)) := by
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
  have pick (u : V) : tot G.vs (fun x => bit (x = u) * f x) = f u :=
    delta u f G.nodup (G.full u)
  simp only [split, tadd, pick]

private theorem four_counts (G : Graph V) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let C : Side V := fun x => x = a ∨ x = b ∨ x = c ∨ x = d
    size G C = 4 ∧ twoE G C =
      2 * (adj G a b + adj G a c + adj G a d +
        adj G b c + adj G b d + adj G c d) := by
  intro C
  have sumFour (f : V → Int) :
      tot G.vs (fun x => bit (C x) * f x) = f a + (f b + (f c + f d)) :=
    tot_four G hab hac had hbc hbd hcd f
  constructor
  · have eq := sumFour (fun _ => 1)
    simp only [Int.mul_one] at eq
    unfold size
    exact eq.trans (by decide)
  · have row (x : V) :
        tot G.vs (fun y => bit (C x) * adj G x y * bit (C y)) =
          bit (C x) * (adj G x a + (adj G x b + (adj G x c + adj G x d))) := by
      calc
        _ = tot G.vs (fun y => bit (C x) * (bit (C y) * adj G x y)) := by
          apply teq
          intro y
          rw [Int.mul_assoc, Int.mul_comm (adj G x y) (bit (C y))]
        _ = _ := by rw [tscale, sumFour]
    have diag (x : V) : adj G x x = 0 := by simp [adj, G.loop]
    have symm (x y : V) : adj G x y = adj G y x := by
      unfold adj
      rw [G.symm x y]
    unfold twoE
    simp only [row, sumFour]
    rw [diag a, diag b, diag c, diag d,
      symm b a, symm c a, symm c b, symm d a, symm d b, symm d c]
    omega

/-- The induced claw with center `a` gives a four-vertex tree egg. -/
theorem claw_four {a b c d : TripleV 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : (KG3 8).edge a b = true) (eac : (KG3 8).edge a c = true)
    (ead : (KG3 8).edge a d = true)
    (nbc : (KG3 8).edge b c = false) (nbd : (KG3 8).edge b d = false)
    (ncd : (KG3 8).edge c d = false) :
    treeFour (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) := by
  let e : EggCert (TripleV 8) := ⟨a, [(b, a), (c, a), (d, a)]⟩
  have eba : (KG3 8).edge b a = true := ((KG3 8).symm b a).trans eab
  have eca : (KG3 8).edge c a = true := ((KG3 8).symm c a).trans eac
  have eda : (KG3 8).edge d a = true := ((KG3 8).symm d a).trans ead
  have checked : chainOK (KG3 8) [e.root] e.rest = true := by
    simp [e, chainOK, eba, eca, eda]
  have ⟨hs, he⟩ := four_counts (KG3 8) hab hac had hbc hbd hcd
  refine ⟨?_, hs, ?_⟩
  · have eq : eggSide e = (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) := by
      funext x; apply propext; simp [eggSide, eggMembers, e]
    rw [← eq]
    exact egg_of_cert (KG3 8) e checked
  · simpa [adj, eab, eac, ead, nbc, nbd, ncd] using he

/-- The induced path in order `a, b, c, d` gives a four-vertex tree egg. -/
theorem path_four {a b c d : TripleV 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : (KG3 8).edge a b = true) (ebc : (KG3 8).edge b c = true)
    (ecd : (KG3 8).edge c d = true)
    (nac : (KG3 8).edge a c = false) (nad : (KG3 8).edge a d = false)
    (nbd : (KG3 8).edge b d = false) :
    treeFour (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) := by
  let e : EggCert (TripleV 8) := ⟨a, [(b, a), (c, b), (d, c)]⟩
  have eba : (KG3 8).edge b a = true := ((KG3 8).symm b a).trans eab
  have ecb : (KG3 8).edge c b = true := ((KG3 8).symm c b).trans ebc
  have edc : (KG3 8).edge d c = true := ((KG3 8).symm d c).trans ecd
  have checked : chainOK (KG3 8) [e.root] e.rest = true := by
    simp [e, chainOK, eba, ecb, edc]
  have ⟨hs, he⟩ := four_counts (KG3 8) hab hac had hbc hbd hcd
  refine ⟨?_, hs, ?_⟩
  · have eq : eggSide e = (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) := by
      funext x; apply propext; simp [eggSide, eggMembers, e]
    rw [← eq]
    exact egg_of_cert (KG3 8) e checked
  · simpa [adj, eab, ebc, ecd, nac, nad, nbd] using he

theorem treeFour_cut {C : Side (TripleV 8)} (h : treeFour C) :
    cut (KG3 8) C = 34 := by
  obtain ⟨_, hs, he⟩ := h
  have hcut := cut_plus_twoE (n := 8) (by decide) C
  rw [hs, he] at hcut
  change cut (KG3 8) C + 6 = 40 at hcut
  omega

end Kneser3.KG83
