import KG83Energy
import KG83Gap

namespace Kneser3.KG83

private theorem energy8_lower (D f : Divisor (TripleV 8))
    (hd : Effective D) (hf : Effective (fire (KG3 8) D f)) :
    -(224 * (deg (KG3 8) D * deg (KG3 8) D)) ≤ energy8 D f := by
  let G := KG3 8
  let d := deg G D
  let w : Divisor (TripleV 8) := fun x => D x + fire G D f x
  have hlen : (G.vs.length : Int) = 56 := by
    change ((KG3 8).vs.length : Int) = 56
    rw [vs_eq, T8_length] <;> rfl
  have hw : tot G.vs w = 2 * d := by
    change tot G.vs (fun x => D x + fire G D f x) = 2 * d
    rw [tadd]
    change d + deg G (fire G D f) = 2 * d
    rw [conserve]
    omega
  have hprod : tot G.vs (fun x => w x * f x) =
      2 * inner8 D f - inner8 f (lap G f) := by
    calc
      _ = tot G.vs (fun x => 2 * (D x * f x) - f x * lap G f x) := by
        apply teq
        intro x
        change (D x + (D x - lap G f x)) * f x =
          2 * (D x * f x) - f x * lap G f x
        rw [Int.add_mul, Int.sub_mul, Int.mul_comm (lap G f x) (f x)]
        omega
      _ = _ := by rw [tsub, tscale]; rfl
  have hexpand (x : TripleV 8) :
      tot G.vs (fun y => w x * (f y - f x)) =
        w x * tot G.vs f - 56 * (w x * f x) := by
    simp only [Int.mul_sub]
    rw [tsub, tconst, tscale, hlen]
  have henergy : energy8 D f =
      tot G.vs (fun x => tot G.vs (fun y => w x * (f y - f x))) := by
    calc
      _ = (2 * d) * tot G.vs f - 56 * tot G.vs (fun x => w x * f x) := by
        rw [hprod, Int.mul_sub]
        change 56 * inner8 f (lap G f) - 112 * inner8 D f +
          (2 * d) * tot G.vs f = _
        omega
      _ = tot G.vs (fun x => w x * tot G.vs f - 56 * (w x * f x)) := by
        rw [tsub, tright, tscale, hw]
      _ = _ := teq fun x => (hexpand x).symm
  have hbound (x : TripleV 8) :
      w x * (-(112 * d)) ≤ tot G.vs (fun y => w x * (f y - f x)) := by
    have hnonneg : 0 ≤ w x := Int.add_nonneg (hd x) (hf x)
    calc
      _ = tot G.vs (fun _ => w x * (-(2 * d))) := by
        rw [tconst, hlen, Int.mul_left_comm 56 (w x)]
        have hmul : (56 : Int) * -(2 * d) = -(112 * d) := by omega
        rw [hmul]
      _ ≤ _ := by
        apply tle
        intro y
        apply Int.mul_le_mul_of_nonneg_left _ hnonneg
        have hgap := firingGap D f hd hf x y
        change f x - f y ≤ 2 * d at hgap
        omega
  change -(224 * (d * d)) ≤ energy8 D f
  rw [henergy]
  calc
    _ = tot G.vs (fun x => w x * (-(112 * d))) := by
      rw [tright, hw, Int.mul_neg, Int.mul_assoc 2 d (112 * d),
        ← Int.mul_assoc d 112 d, Int.mul_comm d 112, Int.mul_assoc 112 d d,
        ← Int.mul_assoc 2 112 (d * d)]
      rfl
    _ ≤ _ := tle hbound

/-- An effective divisor admits an effective firing of least energy. -/
theorem energyMinimum (D : Divisor (TripleV 8)) (hd : Effective D) :
    ∃ f, Effective (fire (KG3 8) D f) ∧
      ∀ g, Effective (fire (KG3 8) D g) → energy8 D f ≤ energy8 D g := by
  have hz : Effective (fire (KG3 8) D (fun _ => 0)) := by
    rw [fire_zero]
    exact hd
  obtain ⟨f, hf, hmax⟩ :=
    boundedMax (P := fun f => Effective (fire (KG3 8) D f))
      (w := fun f => -energy8 D f)
      (b := 224 * (deg (KG3 8) D * deg (KG3 8) D))
      ⟨fun _ => 0, hz⟩ (fun g hg => by
        have hlower := energy8_lower D g hd hg
        omega)
  refine ⟨f, hf, fun g hg => ?_⟩
  have h := hmax g hg
  omega

end Kneser3.KG83
