-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PinsLevels

@[expose] public section

/-!
# The exceptional event of the pins

There are `2k` separators around `U`. A centre of a patch is bad, if the difference of increasing functions of its box is larger than `ε`.
The exceptional event says that at least `k` separators have a bad centre. Off this event at least `k` separators contract the influence of
distant spins (`FKGLaw.exists_event`, second part). The indicator of the event is at most a sum of products of `k` differences of
increasing functions in boxes that are not adjacent, and so the event has a small mean against the square of every conditional mean of a
function of spins off these boxes (third part).
-/

open MeasureTheory

namespace IsingParticleCounting

variable {μ : Measure Config}

/-- An indicator of an event that contains `k` bad levels is at most a sum of products over `k` levels. -/
theorem one_le_sum_powersetCard_prod {κ : Type*} {I₀ I : Finset ℕ} {k : ℕ} (hI : I ⊆ I₀) (hk : k ≤ I.card) {J : ℕ → Finset κ}
    {f : ℕ → κ → ℝ} (h0 : ∀ i, ∀ j ∈ J i, 0 ≤ f i j) (h1 : ∀ i ∈ I, ∃ j ∈ J i, 1 ≤ f i j) :
    1 ≤ ∑ I' ∈ Finset.powersetCard k I₀, ∏ i ∈ I', ∑ j ∈ J i, f i j := by
  obtain ⟨I', hI', hc⟩ := Finset.exists_subset_card_eq hk
  have hs : ∀ i, 0 ≤ ∑ j ∈ J i, f i j := fun i => Finset.sum_nonneg (h0 i)
  refine le_trans ?_ (Finset.single_le_sum (f := fun I' => ∏ i ∈ I', ∑ j ∈ J i, f i j) (fun I' _ => Finset.prod_nonneg fun i _ => hs i)
    (Finset.mem_powersetCard.2 ⟨hI'.trans hI, hc⟩))
  refine Finset.one_le_prod₀ fun i hi => ?_
  obtain ⟨j, hj, hj1⟩ := h1 i (hI' hi)
  exact hj1.trans (Finset.single_le_sum (h0 i) hj)

/-- The number of the levels in two complementary classes. -/
theorem le_card_filter_not {k : ℕ} (P : ℕ → Prop) [DecidablePred P] (h : ¬ k ≤ ((Finset.range (2 * k)).filter P).card) :
    k ≤ ((Finset.range (2 * k)).filter fun i => ¬ P i).card := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * k)) P
  rw [Finset.card_range] at this
  omega

section
variable {R L K₀ : ℕ} {A : Finset Site} {ι : Type*} {J : ℕ → Finset ι} {b : ℕ → ι → Finset Site}

/-- Sites on two separators have a distance of at least `4 L`. -/
theorem Shells.le_latDist (hS : Shells R A (fun i => K₀ + 4 * L * i) J b) {i i' : ℕ} (hii : i ≠ i') {j j' : ι} (hj : j ∈ J i)
    (hj' : j' ∈ J i') {x x' : Site} (hx : x ∈ b i j) (hx' : x' ∈ b i' j') : (4 * L : ℤ) ≤ latDist x x' := by
  have key : ∀ {i i' : ℕ}, i < i' → ∀ {j j' : ι}, j ∈ J i → j' ∈ J i' → ∀ {x x' : Site}, x ∈ b i j → x' ∈ b i' j' →
      (4 * L : ℤ) ≤ latDist x x' := by
    intro i i' hlt j j' hj hj' x x' hx hx'
    obtain ⟨a, ha, h1⟩ := hS.near i j hj x hx
    have h2 := hS.far i' j' hj' x' hx' a ha
    have h3 := latDist_triangle x' x a
    have h4 : 4 * L * i + 4 * L ≤ 4 * L * i' := by
      have := Nat.mul_le_mul_left (4 * L) (Nat.succ_le_of_lt hlt)
      rwa [Nat.succ_eq_add_one, mul_add, mul_one] at this
    have h5 : (4 * L * i + 4 * L : ℤ) ≤ 4 * L * i' := by exact_mod_cast h4
    rw [latDist_comm x' x] at h3
    push_cast at h1 h2
    linarith
  rcases lt_or_gt_of_ne hii with hlt | hlt
  · exact key hlt hj hj' hx hx'
  · rw [latDist_comm]
    exact key hlt hj' hj hx' hx

/-- Boxes of radius `L` around sites on different separators are not adjacent. -/
theorem Shells.sepBoxes (hS : Shells R A (fun i => K₀ + 4 * L * i) J b) (hL1 : 1 ≤ L) {ctr : ℕ → ι → Site}
    (hctr : ∀ i, ∀ j ∈ J i, ctr i j ∈ b i j) {I : Finset ℕ} (c : ∀ i ∈ I, ι) (hc : ∀ i hi, c i hi ∈ J i) :
    SepBoxes I.attach (fun x => ball (ctr x.1 (c x.1 x.2)) L) fun x => sph (ctr x.1 (c x.1 x.2)) L := by
  have hdist : ∀ x x' : {i // i ∈ I}, x ≠ x' → (4 * L : ℤ) ≤ latDist (ctr x.1 (c x.1 x.2)) (ctr x'.1 (c x'.1 x'.2)) := by
    intro x x' hne
    exact hS.le_latDist (fun h => hne (Subtype.ext h)) (hc _ _) (hc _ _) (hctr _ _ (hc _ _)) (hctr _ _ (hc _ _))
  refine ⟨fun x _ y z hyz hy hz => sph_edge hyz hy hz, fun x _ x' _ => ?_, fun x _ x' _ hne => ?_⟩
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    by_cases hxx : x = x'
    · subst hxx; exact sph_off hz hz'
    · have h1 := hdist x x' hxx
      have h2 := latDist_triangle (ctr x.1 (c x.1 x.2)) z (ctr x'.1 (c x'.1 x'.2))
      have h3 := mem_sph.1 hz
      have h4 := mem_ball.1 hz'
      rw [latDist_comm _ z] at h2
      omega
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    have h1 := hdist x x' hne
    have h2 := latDist_triangle (ctr x.1 (c x.1 x.2)) z (ctr x'.1 (c x'.1 x'.2))
    have h3 := mem_ball.1 hz
    have h4 := mem_ball.1 hz'
    rw [latDist_comm _ z] at h2
    omega

/-- One product of differences in boxes that are not adjacent, against the square of a conditional mean. -/
theorem FKGLaw.integral_prod_boxes_le (h : FKGLaw μ) (hM : MarkovLaw μ) {κ : Type*} {I : Finset κ} {y : κ → Site}
    (hQ : SepBoxes I (fun x => ball (y x) L) fun x => sph (y x) L) {N : Finset Site} {s r : ℝ} (hr : 0 ≤ r)
    {Φ Ψ : Site → Config → ℝ} (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x)) (A₂ A₀ : Finset Site)
    {w : Config → ℝ} (hw : DependsOn w (A₀ : Set Site)) (hA₀ : ∀ x ∈ I, Disjoint A₀ (ball (y x) L)) :
    ∫ σ, (∏ x ∈ I, r * (Φ (y x) σ - Ψ (y x) σ)) * cex μ A₂ σ w ^ 2 ∂μ ≤ (∏ _x ∈ I, r * s) * ∫ σ, w σ ^ 2 ∂μ := by
  have hd : ∀ x ∈ I, IsDefect μ (sph (y x) L) (N ∩ ball (y x) L) (r * s) (fun σ => r * Φ (y x) σ) fun σ => r * Ψ (y x) σ :=
    fun x _ => (hdef (y x)).const_mul h hr
  have key := h.integral_prod_defect_mul_sq_le hM hQ (X := fun x => N ∩ ball (y x) L) (fun x _ => Finset.inter_subset_right)
    (s := fun _ => r * s) (Φ := fun x σ => r * Φ (y x) σ) (Ψ := fun x σ => r * Ψ (y x) σ) hd A₂ A₀ hw hA₀
  simpa only [← mul_sub] using key

section
variable {Φ Ψ : Site → Config → ℝ} {N : Finset Site} {s : ℝ}

theorem dependsOn_defect (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x)) (r : ℝ) (x : Site) :
    DependsOn (fun σ => r * (Φ x σ - Ψ x σ)) (N : Set Site) :=
  dependsOn_mono Finset.inter_subset_left (dependsOn_op₂ (fun s t => r * (s - t)) (hdef x).dep_hi (hdef x).dep_lo)

theorem integrable_mul_cex_sq (h : FKGLaw μ) {f : Config → ℝ} (hf : DependsOn f (N : Set Site)) (A₂ : Finset Site) (w : Config → ℝ) :
    Integrable (fun σ => f σ * cex μ A₂ σ w ^ 2) μ := by
  have := h.prob
  exact integrable_of_dependsOn μ (A := N ∪ A₂) (dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left hf)
    (dependsOn_mono Finset.subset_union_right (dependsOn_op (· ^ 2) (dependsOn_cex μ A₂ w))))

/-- The products over the levels in `I`, summed over the choices of one patch for each level. -/
theorem FKGLaw.integral_prod_sum_le (h : FKGLaw μ) (hM : MarkovLaw μ) (hS : Shells R A (fun i => K₀ + 4 * L * i) J b) (hL1 : 1 ≤ L)
    {ctr : ℕ → ι → Site} (hctr : ∀ i, ∀ j ∈ J i, ctr i j ∈ b i j) {r Z : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x)) {I : Finset ℕ} (hZ : ∀ i ∈ I, ((J i).card : ℝ) ≤ Z)
    {J₁ : ℕ → Finset ι} (hJ₁ : ∀ i, J₁ i ⊆ J i) (A₂ A₀ : Finset Site) {w : Config → ℝ} (hw : DependsOn w (A₀ : Set Site))
    (hA₀ : ∀ i, ∀ j ∈ J₁ i, Disjoint A₀ (ball (ctr i j) L)) :
    ∫ σ, (∏ i ∈ I, ∑ j ∈ J₁ i, r * (Φ (ctr i j) σ - Ψ (ctr i j) σ)) * cex μ A₂ σ w ^ 2 ∂μ ≤
      (Z * (r * s)) ^ I.card * ∫ σ, w σ ^ 2 ∂μ := by
  classical
  have hw0 : 0 ≤ ∫ σ, w σ ^ 2 ∂μ := integral_nonneg fun σ => sq_nonneg _
  have hexp : ∀ σ : Config, ∏ i ∈ I, ∑ j ∈ J₁ i, r * (Φ (ctr i j) σ - Ψ (ctr i j) σ) =
      ∑ c ∈ I.pi J₁, ∏ x ∈ I.attach, r * (Φ (ctr x.1 (c x.1 x.2)) σ - Ψ (ctr x.1 (c x.1 x.2)) σ) := fun σ =>
    Finset.prod_sum I J₁ fun i j => r * (Φ (ctr i j) σ - Ψ (ctr i j) σ)
  have hterm : ∀ c ∈ I.pi J₁,
      ∫ σ, (∏ x ∈ I.attach, r * (Φ (ctr x.1 (c x.1 x.2)) σ - Ψ (ctr x.1 (c x.1 x.2)) σ)) * cex μ A₂ σ w ^ 2 ∂μ ≤
        (∏ _x ∈ I.attach, r * s) * ∫ σ, w σ ^ 2 ∂μ := by
    intro c hc
    have hc' : ∀ i hi, c i hi ∈ J₁ i := Finset.mem_pi.1 hc
    exact h.integral_prod_boxes_le hM (y := fun x : {i // i ∈ I} => ctr x.1 (c x.1 x.2))
      (hS.sepBoxes hL1 hctr c fun i hi => hJ₁ i (hc' i hi)) hr hdef A₂ A₀ hw fun x _ => hA₀ _ _ (hc' _ _)
  have hint : ∀ c ∈ I.pi J₁, Integrable (fun σ => (∏ x ∈ I.attach, r * (Φ (ctr x.1 (c x.1 x.2)) σ - Ψ (ctr x.1 (c x.1 x.2)) σ)) *
      cex μ A₂ σ w ^ 2) μ := fun c _ => by
    refine integrable_mul_cex_sq h (N := N) ?_ A₂ w
    exact dependsOn_prod I.attach (X := fun _ => N) (fun x _ => dependsOn_defect hdef r (ctr x.1 (c x.1 x.2))) fun _ _ => subset_rfl
  simp only [hexp, Finset.sum_mul]
  rw [integral_finsetSum _ hint]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hw0
  rw [← Finset.prod_sum I J₁ fun _ _ => r * s, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg hr hs) fun i hi => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hZ i hi)) (mul_nonneg hr hs)
  exact_mod_cast Finset.card_le_card (hJ₁ i)

/-- **Sums of products of differences in the boxes of `k` levels** against the square of a conditional mean. -/
theorem FKGLaw.integral_sum_prod_le (h : FKGLaw μ) (hM : MarkovLaw μ) (hS : Shells R A (fun i => K₀ + 4 * L * i) J b) (hL1 : 1 ≤ L)
    {ctr : ℕ → ι → Site} (hctr : ∀ i, ∀ j ∈ J i, ctr i j ∈ b i j) {r Z : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x)) {k m : ℕ}
    (hZ0 : 0 ≤ Z) (hZ : ∀ i ∈ Finset.range m, ((J i).card : ℝ) ≤ Z) {J₁ : ℕ → Finset ι} (hJ₁ : ∀ i, J₁ i ⊆ J i) (A₂ A₀ : Finset Site)
    {w : Config → ℝ} (hw : DependsOn w (A₀ : Set Site)) (hA₀ : ∀ i, ∀ j ∈ J₁ i, Disjoint A₀ (ball (ctr i j) L)) :
    ∫ σ, (∑ I ∈ Finset.powersetCard k (Finset.range m), ∏ i ∈ I, ∑ j ∈ J₁ i, r * (Φ (ctr i j) σ - Ψ (ctr i j) σ)) *
      cex μ A₂ σ w ^ 2 ∂μ ≤ 2 ^ m * (Z * (r * s)) ^ k * ∫ σ, w σ ^ 2 ∂μ := by
  have hw0 : 0 ≤ ∫ σ, w σ ^ 2 ∂μ := integral_nonneg fun σ => sq_nonneg _
  have hprodI : ∀ I ∈ Finset.powersetCard k (Finset.range m),
      ∫ σ, (∏ i ∈ I, ∑ j ∈ J₁ i, r * (Φ (ctr i j) σ - Ψ (ctr i j) σ)) * cex μ A₂ σ w ^ 2 ∂μ ≤
        (Z * (r * s)) ^ k * ∫ σ, w σ ^ 2 ∂μ := by
    intro I hI
    obtain ⟨hIm, hIk⟩ := Finset.mem_powersetCard.1 hI
    rw [← hIk]
    exact h.integral_prod_sum_le hM hS hL1 hctr hs hr hdef (fun i hi => hZ i (hIm hi)) hJ₁ A₂ A₀ hw hA₀
  have hint : ∀ I ∈ Finset.powersetCard k (Finset.range m),
      Integrable (fun σ => (∏ i ∈ I, ∑ j ∈ J₁ i, r * (Φ (ctr i j) σ - Ψ (ctr i j) σ)) * cex μ A₂ σ w ^ 2) μ := fun I _ => by
    refine integrable_mul_cex_sq h (N := N) ?_ A₂ w
    exact dependsOn_prod I (X := fun _ => N) (f := fun i σ => ∑ j ∈ J₁ i, r * (Φ (ctr i j) σ - Ψ (ctr i j) σ))
      (fun i _ σ τ hστ => Finset.sum_congr rfl fun j _ => dependsOn_defect hdef r (ctr i j) hστ) fun _ _ => subset_rfl
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hint]
  refine (Finset.sum_le_card_nsmul _ _ _ hprodI).trans ?_
  rw [nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (mul_nonneg hZ0 (mul_nonneg hr hs)) k) hw0)
  have h1 : (Finset.powersetCard k (Finset.range m)).card ≤ 2 ^ m := by
    refine (Finset.card_le_card fun I hI => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hI).1).trans ?_
    rw [Finset.card_powerset, Finset.card_range]
  exact_mod_cast h1

/-! ### The event -/

/-- The level `i` has a bad centre. -/
def BadLevel (Φ Ψ : Site → Config → ℝ) (J : ℕ → Finset ι) (ctr : ℕ → ι → Site) (ε : ℝ) (n : Config) (i : ℕ) : Prop :=
  ∃ j ∈ J i, ε < Φ (ctr i j) n - Ψ (ctr i j) n

open Classical in
/-- At least `k` of the first `2k` levels have a bad centre. -/
def badEvent (Φ Ψ : Site → Config → ℝ) (J : ℕ → Finset ι) (ctr : ℕ → ι → Site) (ε : ℝ) (k : ℕ) : Set Config :=
  {n | k ≤ ((Finset.range (2 * k)).filter (BadLevel Φ Ψ J ctr ε n)).card}

theorem dependsOn_badEvent (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x)) (J : ℕ → Finset ι) (ctr : ℕ → ι → Site)
    (ε : ℝ) (k : ℕ) : DependsOn (fun σ => (badEvent Φ Ψ J ctr ε k).indicator (fun _ => (1 : ℝ)) σ) (N : Set Site) := by
  classical
  intro n n' hn
  have hbad : BadLevel Φ Ψ J ctr ε n = BadLevel Φ Ψ J ctr ε n' := funext fun i => propext <| exists_congr fun j =>
    and_congr_right fun _ => by
      have := dependsOn_defect hdef 1 (ctr i j) hn
      simp only [one_mul] at this
      rw [this]
  have hiff : n ∈ badEvent Φ Ψ J ctr ε k ↔ n' ∈ badEvent Φ Ψ J ctr ε k := by
    simp only [badEvent, Set.mem_ofPred_eq, hbad]
  simp only [Set.indicator_apply, hiff]

/-- The indicator of the event is at most a sum of products over `k` levels. A box without pins is not bad. -/
theorem indicator_badEvent_le (h : FKGLaw μ) (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x)) {ε : ℝ} (hε : 0 < ε)
    (hsε : s ≤ ε) (J : ℕ → Finset ι) (ctr : ℕ → ι → Site) (k : ℕ) {J₁ : ℕ → Finset ι}
    (hJ₁ : ∀ i, ∀ j ∈ J i, (N ∩ ball (ctr i j) L).Nonempty → j ∈ J₁ i) (σ : Config) :
    (badEvent Φ Ψ J ctr ε k).indicator (fun _ => (1 : ℝ)) σ ≤
      ∑ I ∈ Finset.powersetCard k (Finset.range (2 * k)), ∏ i ∈ I, ∑ j ∈ J₁ i, ε⁻¹ * (Φ (ctr i j) σ - Ψ (ctr i j) σ) := by
  classical
  have hpos : ∀ x : Site, 0 ≤ ε⁻¹ * (Φ x σ - Ψ x σ) := fun x => mul_nonneg (inv_nonneg.2 hε.le) (sub_nonneg.2 ((hdef x).le σ))
  by_cases hσ : σ ∈ badEvent Φ Ψ J ctr ε k
  · rw [Set.indicator_of_mem hσ]
    have hσ' : k ≤ ((Finset.range (2 * k)).filter (BadLevel Φ Ψ J ctr ε σ)).card := by
      simpa only [badEvent, Set.mem_ofPred_eq] using hσ
    refine one_le_sum_powersetCard_prod (Finset.filter_subset (BadLevel Φ Ψ J ctr ε σ) _) hσ'
      (f := fun i j => ε⁻¹ * (Φ (ctr i j) σ - Ψ (ctr i j) σ)) (fun i j _ => hpos _) fun i hi => ?_
    obtain ⟨j, hj, hjε⟩ := (Finset.mem_filter.1 hi).2
    refine ⟨j, hJ₁ i j hj ?_, ?_⟩
    · by_contra hc
      exact absurd (((hdef (ctr i j)).sub_le_of_empty h (Finset.not_nonempty_iff_eq_empty.1 hc) σ).trans hsε) (not_le.2 hjε)
    · rw [le_inv_mul_iff₀ hε, mul_one]
      exact hjε.le
  · rw [Set.indicator_of_notMem hσ]
    exact Finset.sum_nonneg fun I _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos _

end

/-- A patch in a box with a small influence, further pins and a set `W` outside of the box. -/
theorem FKGLaw.Gam_le_of_box (h : FKGLaw μ) (hM : MarkovLaw μ) (hLR : R ≤ L) {N N'' W B : Finset Site} {n n' : Config} {x : Site}
    {η : ℝ} (hB : ∀ z ∈ B, latDist z x ≤ R) (hn' : ∀ z ∈ N, n' z = n z) (hout : ∀ u ∈ N'', u ∉ ball x L)
    (hW : ∀ w ∈ W, w ∉ ball x L) (hbox : Gam μ (N ∩ ball x L) n B (sph x L) ≤ η) : Gam μ (N ∪ N'') n' B W ≤ η := by
  classical
  have hsplit : N ∪ N'' = N ∩ ball x L ∪ (N ∪ N'') \ ball x L := by
    ext u
    have := hout u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hsplit]
  refine (h.Gam_le_boundary hM (Q := (ball x L : Set Site)) (N ∩ ball x L) ((N ∪ N'') \ ball x L) n' (bd := sph x L)
    (fun z hz => mem_ball.2 (by have := hB z hz; omega)) (fun z hz => (Finset.mem_sdiff.1 hz).2) hW
    (fun z hz => sph_off hz) fun z z' hzz hz hz' => sph_edge hzz hz hz').trans ?_
  rw [Gam_congr_left μ (n' := n) fun z hz => hn' z (Finset.mem_inter.1 hz).1]
  exact hbox

/-- **Off the event** at least `k` separators contract the influence on one piece `B` of `U`. The further pins `N''` are near the
centres. -/
theorem FKGLaw.abs_cpr_sub_le_off_event (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} (hLoc : LocalBound C₀ R μ) (hR : 1 ≤ R)
    (hLR : 8 * R ≤ L) (hK₀ : 16 * L ≤ K₀) (hS : Shells R A (fun i => K₀ + 4 * L * i) J b) {ctr : ℕ → ι → Site}
    (hctr : ∀ i, ∀ j ∈ J i, ctr i j ∈ b i j) {N : Finset Site} {ε Z q : ℝ} (hε : 0 < ε) {Φ Ψ : Site → Config → ℝ}
    (hbox : ∀ x n, Φ x n - Ψ x n ≤ ε → ∀ B : Finset Site, (∀ z ∈ B, latDist z x ≤ R) →
      Gam μ (N ∩ ball x L) n B (sph x L) ≤ 6 * (Real.exp C₀ * ε)) {k : ℕ} (hZ : ∀ i < 2 * k, ((J i).card : ℝ) ≤ Z)
    (hq0 : 0 ≤ q) (hq : Z * (6 * (Real.exp C₀ * ε)) ≤ q) (hq1 : q ≤ 1) {n : Config} (hn : n ∉ badEvent Φ Ψ J ctr ε k)
    {N'' : Finset Site} (hN'' : ∀ u ∈ N'', ∃ a ∈ A, latDist a u ≤ R) {n' : Config} (hn' : ∀ x ∈ N, n' x = n x) {B : Finset Site}
    {a : Site} (ha : a ∈ A) (hB : ∀ y ∈ B, latDist a y ≤ R) {V : Finset Site}
    (hV : ∀ v ∈ V, ∀ a ∈ A, ((K₀ + 4 * L * (2 * k) : ℕ) : ℤ) < latDist v a) (ξ ζ ζ' : Config) :
    |cpr μ (N ∪ N'' ∪ V) ((N ∪ N'').piecewise n' ζ) B ξ - cpr μ (N ∪ N'' ∪ V) ((N ∪ N'').piecewise n' ζ') B ξ| ≤
      Real.exp C₀ * q ^ k * cpr μ (N ∪ N'') n' B ξ := by
  classical
  have hn₁ : ¬ k ≤ ((Finset.range (2 * k)).filter (BadLevel Φ Ψ J ctr ε n)).card := by
    simpa only [badEvent, Set.mem_ofPred_eq] using hn
  have hgood : ∀ i, (i < 2 * k ∧ ¬ BadLevel Φ Ψ J ctr ε n i) → ∀ W : Finset Site,
      (∀ w ∈ W, ∀ a ∈ A, ((K₀ + 4 * L * (i + 1) : ℕ) : ℤ) < latDist w a) → ∑ j ∈ J i, Gam μ (N ∪ N'') n' (b i j) W ≤ q := by
    rintro i ⟨hik, hgi⟩ W hW
    have hterm : ∀ j ∈ J i, Gam μ (N ∪ N'') n' (b i j) W ≤ 6 * (Real.exp C₀ * ε) := by
      intro j hj
      have hxb : ctr i j ∈ b i j := hctr i j hj
      generalize hx : ctr i j = x at hxb
      have hωx : Φ x n - Ψ x n ≤ ε := by
        rw [← hx]; exact not_lt.1 fun hc => hgi ⟨j, hj, hc⟩
      have hbx : ∀ z ∈ b i j, latDist z x ≤ R := fun z hz => (hS.covered i j hj).latDist_le hR hz hxb
      obtain ⟨a', ha', hxa⟩ := hS.near i j hj x hxb
      refine h.Gam_le_of_box hM (by omega) hbx hn' (fun u hu hu2 => ?_) (fun w hw hw2 => ?_) (hbox x n hωx _ hbx)
      · obtain ⟨a₁, ha₁, h1⟩ := hN'' u hu
        have h2 := hS.far i j hj x hxb a₁ ha₁
        have h3 := mem_ball.1 hu2
        have h4 := latDist_triangle x u a₁
        rw [latDist_comm x u, latDist_comm u a₁] at h4
        have h5 : (0 : ℤ) ≤ 4 * L * i := by positivity
        push_cast at h2
        omega
      · have h1 := hW w hw a' ha'
        have h2 := latDist_triangle w x a'
        have h3 := mem_ball.1 hw2
        have h4 : 4 * L * (i + 1) = 4 * L * i + 4 * L := by ring
        rw [h4] at h1
        push_cast at h1 hxa
        omega
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hZ i hik) (by positivity)).trans hq
  have hstep : ∀ i, K₀ + 4 * L * i < K₀ + 4 * L * (i + 1) := fun i => by
    have h4 : 4 * L * (i + 1) = 4 * L * i + 4 * L := by ring
    omega
  have key := h.abs_cpr_sub_le_levels hM hLoc hR (K := fun i => K₀ + 4 * L * i) hstep
    (by simp only [mul_zero, add_zero]; omega) hS (N ∪ N'') n' ha (fun y hy => by rw [latDist_comm]; exact hB y hy)
    (fun i => i < 2 * k ∧ ¬ BadLevel Φ Ψ J ctr ε n i) (q := q) hgood ξ (2 * k) V hV ζ ζ'
  refine key.trans ?_
  rw [← mul_assoc, mul_comm (q ^ _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 ?_) (Real.exp_pos _).le)
    (cpr_nonneg _ _ _ _ _)
  refine (le_card_filter_not _ hn₁).trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun i hi => ?_)))
  exact ⟨fun hb => ⟨Finset.mem_range.1 hi, hb⟩, fun hb => hb.2⟩

end

/-- **The exceptional event.** Let `U` be covered by `p` unit squares. There are `2k` separators with at most `Z` patches each, at the
distances `K₀ + 4 L i`. Suppose that for every box `ball x L` there is a difference `Φ x - Ψ x` of increasing functions of the pins in the box
with a size at most `s ≤ ε`, and that the influence across the box is at most `6 e^{C₀} ε`, if `Φ x - Ψ x ≤ ε`. Then there is an event `B`
of the pins so that `Γ_n(U, V) ≤ 6 p e^{C₀} q^k` for `n ∉ B` and all sets `V` beyond the separators, and the mean of the indicator of `B`
times the square of a conditional mean of a function `w` of distant spins is at most `(4 Z s / ε)^k` times the mean of `w²`. -/
theorem FKGLaw.exists_event (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} {R L K₀ k p : ℕ} (hLoc : LocalBound C₀ R μ) (hR : 1 ≤ R)
    (hLR : 8 * R ≤ L) (hK₀ : 16 * L ≤ K₀) {U : Finset Site} (N : Finset Site) (hU : CoveredBy R p (U : Set Site)) {s ε Z q : ℝ}
    (hs : 0 ≤ s) (hsε : s ≤ ε) (hε : 0 < ε) {Φ Ψ : Site → Config → ℝ}
    (hdef : ∀ x, IsDefect μ (sph x L) (N ∩ ball x L) s (Φ x) (Ψ x))
    (hbox : ∀ x n, Φ x n - Ψ x n ≤ ε → ∀ B : Finset Site, (∀ z ∈ B, latDist z x ≤ R) →
      Gam μ (N ∩ ball x L) n B (sph x L) ≤ 6 * (Real.exp C₀ * ε)) (hZ0 : 0 ≤ Z)
    (hZ : ∀ i < 2 * k, ((p * (4 * (2 * (K₀ + 4 * L * i + 1) / R + 1)) : ℕ) : ℝ) ≤ Z) (hq : Z * (6 * (Real.exp C₀ * ε)) ≤ q) (hq1 : q ≤ 1)
    (hqk : Real.exp C₀ * q ^ k ≤ 1 / 4) :
    ∃ B : Set Config, DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site) ∧
      (∀ V : Finset Site, (∀ u ∈ U, ∀ v ∈ V, ((K₀ + 4 * L * (2 * k) : ℕ) : ℤ) < latDist u v) → ∀ n : Config, n ∉ B →
        Gam μ N n U V ≤ 6 * p * (Real.exp C₀ * q ^ k)) ∧
      ∀ (A₂ A₀ : Finset Site) (w : Config → ℝ), DependsOn w (A₀ : Set Site) → (∀ y ∈ A₀, ∀ z ∈ N, (2 * L : ℤ) < latDist y z) →
        ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * cex μ A₂ σ w ^ 2 ∂μ ≤ 2 ^ (2 * k) * (Z * (ε⁻¹ * s)) ^ k * ∫ σ, w σ ^ 2 ∂μ := by
  classical
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  obtain ⟨P, A, hPU, hAU, hAp, hPA⟩ := exists_pieces hR hU
  obtain ⟨J, b, hS, hJ, hne⟩ := exists_shells hR A fun i => K₀ + 4 * L * i
  have hJZ : ∀ i < 2 * k, ((J i).card : ℝ) ≤ Z := fun i hi => by
    refine le_trans ?_ (hZ i hi)
    exact_mod_cast (hJ i).trans (Nat.mul_le_mul_right _ hAp)
  obtain ⟨ctr, hctr⟩ : ∃ ctr : ℕ → Site × (Bool × Bool) × ℕ → Site, ∀ i, ∀ j ∈ J i, ctr i j ∈ b i j := by
    refine ⟨fun i j => if hj : (b i j).Nonempty then hj.choose else 0, fun i j hj => ?_⟩
    simp only [dite_eq_left (hne i j hj)]
    exact (hne i j hj).choose_spec
  refine ⟨badEvent Φ Ψ J ctr ε k, dependsOn_badEvent hdef J ctr ε k, fun V hV n hn => ?_, fun A₂ A₀ w hw hA₀ => ?_⟩
  · -- off the event, piece by piece
    have hVK : ∀ v ∈ V, ∀ a ∈ A, ((K₀ + 4 * L * (2 * k) : ℕ) : ℤ) < latDist v a := fun v hv a ha => by
      rw [latDist_comm]; exact hV a (hAU ha) v hv
    let I : Finset (Fin p) := Finset.univ.filter fun i => (P i).Nonempty
    have hIU : I.biUnion P = U := by
      rw [← hPU]
      refine Finset.Subset.antisymm (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)) fun x hx => ?_
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨hi, x, hxi⟩, hxi⟩
    have hUA : ∀ u ∈ U, ∃ a ∈ A, latDist a u ≤ R := fun u hu => by
      rw [← hPU] at hu
      obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨a, ha, h1⟩ := hPA i ⟨u, hui⟩
      exact ⟨a, ha, h1 u hui⟩
    have hdisV : ∀ i ∈ I, Disjoint (P i) V := fun i hi => Finset.disjoint_left.2 fun u hu huV => by
      have h1 := hV u (hPU ▸ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hu⟩) u huV
      rw [latDist_self] at h1
      omega
    have key : Gam μ N n (I.biUnion P) V ≤ 6 * I.card * (Real.exp C₀ * q ^ k) := by
      refine h.Gam_biUnion_le_of_osc N n I P hdisV hqk fun N'' hN'' n' hn' i hi e ζ ζ' => ?_
      obtain ⟨a, ha, haP⟩ := hPA i (Finset.mem_filter.1 hi).2
      exact h.abs_cpr_sub_le_off_event hM hLoc hR hLR hK₀ hS hctr hε hbox hJZ hq0 hq hq1 hn
        (fun u hu => hUA u (hIU ▸ hN'' hu)) hn' ha haP hVK (fun _ => e) ζ ζ'
    rw [hIU] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hIp : (I.card : ℝ) ≤ p := by exact_mod_cast (Finset.card_le_univ I).trans (Fintype.card_fin p).le
    linarith
  · -- the mean of the indicator
    let J₁ : ℕ → Finset (Site × (Bool × Bool) × ℕ) := fun i => (J i).filter fun j => (N ∩ ball (ctr i j) L).Nonempty
    have hJ₁ : ∀ i, J₁ i ⊆ J i := fun i => Finset.filter_subset _ _
    have hA₀J : ∀ i, ∀ j ∈ J₁ i, Disjoint A₀ (ball (ctr i j) L) := fun i j hj => Finset.disjoint_left.2 fun y hy hyb => by
      obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨hzN, hzb⟩ := Finset.mem_inter.1 hz
      have h1 := hA₀ y hy z hzN
      have h2 := latDist_triangle y (ctr i j) z
      have h3 := mem_ball.1 hyb
      have h4 := mem_ball.1 hzb
      rw [latDist_comm (ctr i j) z] at h2
      omega
    have hF : DependsOn (fun σ => ∑ I ∈ Finset.powersetCard k (Finset.range (2 * k)), ∏ i ∈ I, ∑ j ∈ J₁ i,
        ε⁻¹ * (Φ (ctr i j) σ - Ψ (ctr i j) σ)) (N : Set Site) := fun σ τ hστ =>
      Finset.sum_congr rfl fun I _ => Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        dependsOn_defect hdef ε⁻¹ (ctr i j) hστ
    refine le_trans (integral_mono (integrable_mul_cex_sq h (dependsOn_badEvent hdef J ctr ε k) A₂ w)
      (integrable_mul_cex_sq h hF A₂ w) fun σ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (h.integral_sum_prod_le hM hS (by omega) hctr hs (inv_nonneg.2 hε.le) hdef (k := k) (m := 2 * k) hZ0
        (fun i hi => hJZ i (Finset.mem_range.1 hi)) hJ₁ A₂ A₀ hw hA₀J)
    exact indicator_badEvent_le h hdef hε hsε J ctr k (fun i j hj hne => Finset.mem_filter.2 ⟨hj, hne⟩) σ

end IsingParticleCounting
