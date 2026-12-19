import KG83

/-!
# KG(8,3): template (c), an UPPER bound on the scramble number, and the certificate `kg83_sn_le_34`

`sn (KG3 8) ≤ t` from a separator certificate: a vertex set H with |H| ≤ t, and a block labelling of the vertices
outside H such that no edge joins two different blocks outside H, and every block B has |B| ≤ t and cut(B) ≤ t.

Argument (for any scramble S of order sn): if H hits S, then sn ≤ |H| ≤ t. Otherwise some egg C avoids H; being
connected in G − H, it lies inside one block B. If some egg lies outside B, then B is an egg-cut, so sn ≤ cut(B) ≤ t;
otherwise every egg meets B, so B is a hitting set and sn ≤ |B| ≤ t.
-/

namespace Kneser3
namespace KG83

structure SnUpperCert where
  t : Int
  H : TripleV 8 → Bool
  blk : TripleV 8 → Nat
  nb : Nat

def inH (c : SnUpperCert) : Side (TripleV 8) := fun x => c.H x = true

def blkSide (c : SnUpperCert) (b : Nat) : Side (TripleV 8) := fun x => c.H x = false ∧ c.blk x = b

instance (c : SnUpperCert) : DecidablePred (inH c) := fun x => inferInstanceAs (Decidable (c.H x = true))

instance (c : SnUpperCert) (b : Nat) : DecidablePred (blkSide c b) :=
  fun x => inferInstanceAs (Decidable (c.H x = false ∧ c.blk x = b))

def snUpperCheck (c : SnUpperCert) : Bool :=
  decide (tot T8 (fun x => if inH c x then 1 else 0) ≤ c.t) &&
  T8.all (fun x => c.H x || decide (c.blk x < c.nb)) &&
  T8.all (fun x => T8.all (fun y => !(disj3 x y) || c.H x || c.H y || decide (c.blk x = c.blk y))) &&
  (List.range c.nb).all (fun b =>
    decide (tot T8 (fun x => if blkSide c b x then 1 else 0) ≤ c.t) &&
    decide (tot T8 (fun x => tot T8 (fun y =>
      (if blkSide c b x then 1 else 0) * (if disj3 x y then 1 else 0) * (if blkSide c b y then 0 else 1))) ≤ c.t))

/-- **Template (c):** a checked separator certificate bounds the scramble number of KG(8,3) from above. -/
theorem sn_upper_of_cert (c : SnUpperCert) (h : snUpperCheck c = true) : sn (KG3 8) ≤ c.t := by
  simp only [snUpperCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hH, hlab⟩, hedge⟩, hblk⟩ := h
  obtain ⟨S, hs, hhit, hcut⟩ := (sn_max (KG3 8)).1
  by_cases hits : Hits S (inH c)
  · have := hhit _ hits
    rw [size_dec] at this
    omega
  · have miss : ∃ C ∈ S, ¬ meets C (inH c) := by
      apply Classical.byContradiction
      intro hn
      exact hits fun C hC => Classical.byContradiction fun e => hn ⟨C, hC, e⟩
    obtain ⟨C, hC, hmC⟩ := miss
    obtain ⟨x, hx⟩ := (hs C hC).1
    have hxH : c.H x = false := by
      cases hxv : c.H x
      · rfl
      · exact absurd ⟨x, hx, hxv⟩ hmC
    have hxb : c.blk x < c.nb := by
      rcases hlab x (T8_full x) with h1 | h1
      · rw [hxH] at h1; cases h1
      · exact h1
    have hin : inside C (blkSide c (c.blk x)) := by
      intro z hz
      apply Classical.byContradiction
      intro hzA
      obtain ⟨u, v, hu, hv, hAu, hAv, huv⟩ := (hs C hC).2 (blkSide c (c.blk x)) ⟨x, hx, hxH, rfl⟩ ⟨z, hz, hzA⟩
      have huH : c.H u = false := by
        cases huv' : c.H u
        · rfl
        · exact absurd ⟨u, hu, huv'⟩ hmC
      have hvH : c.H v = false := by
        cases hvv' : c.H v
        · rfl
        · exact absurd ⟨v, hv, hvv'⟩ hmC
      have he := hedge u (T8_full u) v (T8_full v)
      have hd : disj3 u v = true := huv
      rw [hd, huH, hvH] at he
      simp at he
      exact hAv ⟨hvH, he.symm.trans hAu.2⟩
    obtain ⟨hsz, hct⟩ := hblk (c.blk x) hxb
    by_cases sp : ∃ C' ∈ S, inside C' (outside (blkSide c (c.blk x)))
    · have := hcut (blkSide c (c.blk x)) ⟨⟨C, hC, hin⟩, sp⟩
      rw [cut_dec] at this
      omega
    · have hA : Hits S (blkSide c (c.blk x)) := by
        intro C' hC'
        apply Classical.byContradiction
        intro hn
        exact sp ⟨C', hC', fun y hy hyA => hn ⟨y, hy, hyA⟩⟩
      have := hhit (blkSide c (c.blk x)) hA
      rw [size_dec] at this
      omega

/-- Sanity: the star-complement separator (H = triples avoiding 0; each triple containing 0 is its own block, labelled by
    its two other elements) gives
    sn ≤ 35 through template (c). -/
def starSnCert : SnUpperCert where
  t := 35
  H := fun x => decide (x.val.1.val ≠ 0)
  blk := fun x => 8 * x.val.2.1.val + x.val.2.2.val
  nb := 64

theorem starSnCert_ok : snUpperCheck starSnCert = true := by
  decide +kernel

theorem kg83_sn_upper_35 : sn (KG3 8) ≤ 35 := sn_upper_of_cert starSnCert starSnCert_ok

/-! ### The sprint certificate: sn(KG(8,3)) ≤ 34

An explicit order-34 separator certificate: a 34-vertex separator ("hit") and 10 blocks ("bad_shores") covering the other 22 vertices
(6 singletons with cut 10 and 4 four-vertex blocks with cut 34). Vertices are numbered 0..55 lexicographically, which is the
order of `T8` (= `triples 8`); `lookIdx` reads the tables through `idx`. The tables are untrusted data: `snCert34_ok` checks
every condition of template (c) by kernel evaluation. -/

def snHitTbl : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]

def snBlockTbl : List Nat := [0, 1, 2, 3, 1, 1, 4, 5, 6, 4, 4, 7, 8, 0, 0, 9, 7, 7, 8, 8, 0, 0, 8, 7, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def snCert34 : SnUpperCert where
  t := 34
  H := lookIdx snHitTbl false
  blk := lookIdx snBlockTbl 0
  nb := 10

theorem snCert34_ok : snUpperCheck snCert34 = true := by
  decide +kernel

/-- **Kernel-checked upper bound:** sn(KG(8,3)) ≤ 34. -/
theorem kg83_sn_le_34 : sn (KG3 8) ≤ 34 := sn_upper_of_cert snCert34 snCert34_ok

/-- The scramble-number interval with the new upper end: 18 ≤ sn(KG(8,3)) ≤ 34. -/
theorem kg83_sn_interval : 18 ≤ sn (KG3 8) ∧ sn (KG3 8) ≤ 34 := ⟨kg83_lower_18, kg83_sn_le_34⟩

end KG83
end Kneser3
