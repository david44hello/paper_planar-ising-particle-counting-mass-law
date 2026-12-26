-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.InfluenceCell
public import IsingParticleCounting.Proofs.DistantSign

@[expose] public section

/-!
# The starting bound for a distant set

`CellTest.patchRatio_start`: in the field `u` the relative error for a unit patch and any set at distance more than `2n / R` is at most
`C (R / (u n))²`.
-/

open LatticeGibbs MeasureTheory

namespace IsingParticleCounting

/-- The probabilities in infinite volume are invariant under translations. -/
theorem pr_law_translate {u : ℝ} (hu : 0 ≤ u) (R : ℕ) (a : Site) (B : Finset Site) (ξ : Config) :
    pr (law u R) (B.map (Equiv.subRight a).toEmbedding) ξ = pr (law u R) B fun x => ξ (x - a) := by
  have hadj : ∀ y z : Site, Adj (Equiv.addRight a y) (Equiv.addRight a z) ↔ Adj y z := fun y z => by simp [Adj]
  have h1 := (law_symm hu R (Equiv.addRight a) hadj).measureReal_preimage
    (measurableSet_cyl (B.map (Equiv.subRight a).toEmbedding) ξ).nullMeasurableSet
  rw [pr, ← h1, pr]
  congr 1
  ext σ
  simp only [Set.mem_preimage, mem_cyl, Finset.mem_map_equiv]
  constructor
  · intro hh x hx
    have := hh (x - a) (by simpa using hx)
    simpa using this
  · intro hh x hx
    have := hh _ hx
    simpa using this

/-- It is enough to consider patches that contain the origin. -/
theorem patchRatio_of_origin {u : ℝ} (hu : 0 ≤ u) {R : ℕ} (hR : 1 ≤ R) {s y : ℝ} (hy : 0 ≤ y)
    (h : ∀ U V : Finset Site, CoveredBy R 1 (U : Set Site) → (∀ x ∈ U, latDist 0 x ≤ R) → (∀ x ∈ V, s ≤ siteDist R 0 x) → ∀ b c : Bool,
      |pr (law u R) (U ∪ V) (two U b c) - pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)| ≤
        y * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c))) : PatchRatio R (law u R) s y := by
  classical
  intro U V hU hUV b c
  have := isProbabilityMeasure_law hu R
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have e1 : pr (law u R) (∅ ∪ V) (two ∅ b c) = pr (law u R) V fun _ => c := by
      rw [Finset.empty_union]
      exact pr_congr _ fun x _ => by simp [two]
    rw [e1, pr_empty, one_mul, sub_self, abs_zero]
    exact mul_nonneg hy (pr_nonneg _ _ _)
  let e := (Equiv.subRight a).toEmbedding
  have h1 := h (U.map e) (V.map e) (by
      obtain ⟨d, hd⟩ := hU
      refine ⟨fun i => ((d i).1 - a.1 / R, (d i).2 - a.2 / R), fun x hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      obtain ⟨i, h2, h3⟩ := hd z hz
      refine ⟨i, ?_, ?_⟩
      · have : (((z - a).1 : ℤ) : ℝ) / R - ((d i).1 - a.1 / R) = (z.1 : ℝ) / R - (d i).1 := by
          rw [Prod.fst_sub]; push_cast; ring
        change |(((z - a).1 : ℤ) : ℝ) / R - ((d i).1 - a.1 / R)| ≤ 1 / 2
        rw [this]; exact h2
      · have : (((z - a).2 : ℤ) : ℝ) / R - ((d i).2 - a.2 / R) = (z.2 : ℝ) / R - (d i).2 := by
          rw [Prod.snd_sub]; push_cast; ring
        change |(((z - a).2 : ℤ) : ℝ) / R - ((d i).2 - a.2 / R)| ≤ 1 / 2
        rw [this]; exact h3)
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
      change latDist 0 (z - a) ≤ R
      have e1 : latDist 0 (z - a) = latDist a z := by simp [latDist]
      rw [e1]
      obtain ⟨d, hd⟩ := hU
      obtain ⟨i, h2, h3⟩ := hd a ha
      obtain ⟨j, h4, h5⟩ := hd z hz
      have hij : j = i := Subsingleton.elim _ _
      subst hij
      have key : ∀ s t c : ℝ, |s / R - c| ≤ 1 / 2 → |t / R - c| ≤ 1 / 2 → |s - t| ≤ R := by
        intro s t c hs ht
        have h6 : |s / R - t / R| ≤ 1 := by
          rw [abs_le] at hs ht ⊢
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
        rwa [← sub_div, abs_div, abs_of_pos hR0, div_le_one hR0] at h6
      have h6 := key _ _ _ h2 h4
      have h7 := key _ _ _ h3 h5
      refine max_le ?_ ?_
      · exact_mod_cast h6
      · exact_mod_cast h7)
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
      change s ≤ siteDist R 0 (z - a)
      have e1 : latDist 0 (z - a) = latDist a z := by simp [latDist]
      rw [siteDist_eq, e1, ← siteDist_eq]
      exact hUV a ha z hz) b c
  rw [← Finset.map_union, pr_law_translate hu, pr_law_translate hu, pr_law_translate hu] at h1
  have e1 : pr (law u R) (U ∪ V) (fun x => two (U.map e) b c (x - a)) = pr (law u R) (U ∪ V) (two U b c) := by
    refine pr_congr _ fun x _ => ?_
    have : x - a ∈ U.map e ↔ x ∈ U := by simp [e]
    by_cases hx : x ∈ U
    · simp only [two, Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ (this.2 hx)]
    · simp only [two, Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ fun hh => hx (this.1 hh)]
  rwa [e1] at h1

/-- The influence in infinite volume, given constant spins around a square. -/
theorem cpr_outerBdry_law {u : ℝ} (hu : 0 ≤ u) (R : ℕ) {Λ T : Finset Site} (hT : T ⊆ Λ) (e : Bool) :
    cpr (law u R) (outerBdry Λ) (fun _ => e) T (fun _ => true) =
      finPr (betaR R) (scaledField R fun _ => u) Λ (fun _ => e) T fun _ => true := by
  classical
  obtain ⟨μ, hμ, hlaw⟩ := exists_law hu R
  have hdisj : Disjoint T (outerBdry Λ) := Finset.disjoint_left.2 fun x hx hxo => (mem_outerBdry.1 hxo).1 (hT hx)
  rw [(law_fkg hu R).cpr_eq_cex, Finset.sdiff_eq_self_of_disjoint hdisj, hlaw,
    cex_outerBdry_const (betaR_nonneg R) (field_nonneg hu R) hμ Λ e (dependsOn_mono hT (dependsOn_indicator_cyl T _))]
  rfl

variable {C₀ K₁ H : ℝ} {N R l : ℕ} {A : Site → Finset Site}

/-- **The starting bound.** -/
theorem CellTest.patchRatio_start (hT : CellTest C₀ K₁ H N R l A) {C₁ : ℝ} (hP : PlusMeanBound C₁ R) {κ : ℝ} (hκ : (R : ℝ) ≤ κ * l)
    {n : ℕ} (hn : 16 * (H + 2) * R ≤ n) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {s : ℝ} (hs : 2 * (n : ℝ) < s * R) :
    PatchRatio R (law u R) s (Real.exp C₀ * ((9 * κ) ^ 2 * (12 * K₁ *
      (384 * (34 * K₁ * (28 * (1 + 2 * |C₁|) + 20 * C₀) + C₀ * (48 * (H + 1)) ^ 2)) + C₀ * (8 * (H + 1)) ^ 2)) * (R / (u * n)) ^ 2) := by
  classical
  have hl := hT.hl
  have hH := hT.hH
  have hC₀ := hT.hC₀
  have hK₁ := hT.hK₁
  have hR := hT.hR
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlR : (l : ℝ) ≤ R := by exact_mod_cast hT.hlR
  have hlRN := hT.hlR
  have hR0 : (0 : ℝ) < R := by linarith
  have hκ1 : 1 ≤ κ := by
    by_contra hh
    have : κ * l < 1 * l := mul_lt_mul_of_pos_right (not_le.1 hh) (by linarith)
    linarith
  have hn96 : 96 * (R : ℝ) ≤ n := by nlinarith
  have hn96' : 96 * R ≤ n := by exact_mod_cast hn96
  set K := 384 * (34 * K₁ * (28 * (1 + 2 * |C₁|) + 20 * C₀) + C₀ * (48 * (H + 1)) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set E := 12 * K₁ * K + C₀ * (8 * (H + 1)) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hfkg := law_fkg hu.le R
  have hM := law_markov hu.le R
  have hL := localBound_of_cross hT.cross hR hu.le
  refine patchRatio_of_origin hu.le hR (by positivity) fun U V hU hUR hV b c => ?_
  set Λ := sqr 0 (2 * n)
  set T := outerBdry (sqr 0 (2 * R)) with hTdef
  have hTd : ∀ x ∈ T, latDist 0 x = 2 * R + 1 := by
    intro x hx
    obtain ⟨h1, z, hz, hzx⟩ := mem_outerBdry.1 hx
    have h2 := mem_sqr_iff.1 hz
    have h3 := latDist_triangle 0 z x
    have h4 := hzx.latDist_le
    rw [mem_sqr_iff] at h1
    push_cast at h1 h2
    omega
  have hTΛ : T ⊆ Λ := fun x hx => mem_sqr_iff.2 (by rw [hTd x hx]; push_cast; omega)
  have h1 := patchRatio_of_ring (D := (Λ : Set Site)) (D' := (sqr 0 (2 * R) : Set Site)) (M := outerBdry Λ) (T := T) hfkg hM hL hR hU
    (fun x hx y hy => by
      have h2 := hUR x hx
      have h3 := hTd y hy
      have h4 := latDist_triangle 0 x y
      have h5 : (R : ℤ) ≤ latDist x y := by omega
      have h6 : (R : ℝ) ≤ latDist x y := by exact_mod_cast h5
      rw [siteDist_eq, le_div_iff₀ hR0]
      linarith)
    (fun x hx => Finset.mem_coe.2 (mem_sqr_iff.2 (by have := hUR x hx; push_cast; omega)))
    (Finset.coe_subset.2 (sqr_mono 0 (by omega))) (fun x hx => (mem_outerBdry.1 hx).1)
    (fun x hx hxΛ => by
      have h2 := hV x hx
      rw [siteDist_eq, le_div_iff₀ hR0] at h2
      have h3 := mem_sqr_iff.1 (Finset.mem_coe.1 hxΛ)
      have h4 : (latDist 0 x : ℝ) ≤ 2 * n := by exact_mod_cast h3
      linarith)
    (fun x hx => hTΛ hx) (fun x y hxy hx hy => mem_outerBdry.2 ⟨hy, x, hx, hxy⟩)
    (fun x y hxy hx hy => mem_outerBdry.2 ⟨hy, x, hx, hxy⟩) b c
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _)))
  rw [cpr_outerBdry_law hu.le R hTΛ, cpr_outerBdry_law hu.le R hTΛ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change logInfluence R (fun _ => u) Λ T ≤ _
  -- the cover by cells
  set W := sqr 0 (4 * R / l)
  have hW : ∀ w ∈ W, (l : ℝ) * latDist 0 w ≤ n / 4 := by
    intro w hw
    have h2 := mem_sqr_iff.1 hw
    have h3 : (l : ℤ) * latDist 0 w ≤ 4 * R := by
      have h4 : ((l * (4 * R / l) : ℕ) : ℤ) ≤ (4 * R : ℕ) := by exact_mod_cast Nat.mul_div_le _ _
      have h5 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg l)
      push_cast at h4 h5 ⊢
      linarith
    have h4 : (l : ℝ) * latDist 0 w ≤ 4 * R := by exact_mod_cast h3
    linarith
  have hinner := hT.inner_influence hP hn hu hu1
  have h2 := pinInfl_biUnion_le (β := betaR R) (h := scaledField R fun _ => u) (Λ := Λ) (betaR_nonneg R)
    (fun x _ => scaledField_nonneg hu.le R x) W (fun w => cell l w) hTΛ
    (fun w hw => hT.cell_subset (by push_cast; linarith [hW w hw])) fun x hx => by
      obtain ⟨w, hw⟩ := exists_cell hl x
      refine ⟨w, mem_sqr_iff.2 ?_, hw⟩
      have h3 := latDist_triangle 0 x (cellPt l w)
      rw [latDist_cellPt, latDist_comm x, hTd x hx] at h3
      have h4 := mem_sqr_iff.1 hw
      obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (latDist_nonneg 0 w)
      rw [hz] at h3 ⊢
      have h5 : l * z ≤ 4 * R := by
        have : (l : ℤ) * z ≤ 4 * R := by omega
        exact_mod_cast this
      exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])
  refine h2.trans ((Finset.sum_le_card_nsmul _ _ _ fun w hw => hT.logInfluence_cell_le hK0 hn hu hu1 hinner (hW w hw)).trans ?_)
  rw [nsmul_eq_mul, card_sqr, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE0) (by positivity)
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h3 : ((4 * R / l : ℕ) : ℝ) ≤ 4 * κ := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  linarith

end IsingParticleCounting
