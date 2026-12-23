/-
The sign of a map between oriented complexes.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.SignedVolume


/-!
# The sign with which a map carries orientations

A map `g` between oriented complexes has the sign `ε` on a set `S` when, wherever `n + 1` points
of `S` are mapped affinely, `ε` times the product of their signed volume and that of their images
is not negative.  The sign is decided on any finite cover by simplices, inverses have the same
sign and signs of composites multiply.

## Main definitions and results

* `HandleCalculus.HasSign`: the definition.
* `HandleCalculus.hasSign_of_cover`, `HandleCalculus.hasSign_of_top`.
* `HandleCalculus.HasSign.symm`, `HandleCalculus.HasSign.comp`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Matrix

namespace HandleCalculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [DecidableEq G] {n : ℕ}

/-- The map `g` carries `ω` to `ε` times `ω'` on `S`: where `g` is affine on the simplex on
`n + 1` points of `S`, `ε` times the product of the two signed volumes is not negative. -/
def HasSign {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} (ω : K.Orientation n)
    (ω' : K'.Orientation n) (g : E → F) (S : Set E) (ε : ℝ) : Prop :=
  ∀ (p : Fin (n + 1) → E) (c c' : ℝ), convexHull ℝ (Set.range p) ⊆ S →
    (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i)) →
      ω.HasSignedVolume p c → ω'.HasSignedVolume (g ∘ p) c' → 0 ≤ ε * (c * c')

omit [DecidableEq E] in
/-- A barycentric combination of the points lies in their convex hull. -/
theorem combination_mem_convexHull {w : Fin (n + 1) → ℝ}
    (hw : w ∈ _root_.stdSimplex ℝ (Fin (n + 1))) (p : Fin (n + 1) → E) :
    ∑ i, w i • p i ∈ convexHull ℝ (Set.range p) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2
    fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)

omit [DecidableEq E] in
/-- A point of the convex hull of the points is a barycentric combination. -/
theorem exists_stdSimplex_of_mem_convexHull {p : Fin (n + 1) → E} {x : E}
    (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∑ i, w i • p i = x := by
  have hlin : IsLinearMap ℝ fun w : Fin (n + 1) → ℝ ↦ ∑ i, w i • p i :=
    ⟨fun v w ↦ by simp [add_smul, Finset.sum_add_distrib],
      fun c w ↦ by simp [mul_smul, Finset.smul_sum]⟩
  refine convexHull_min ?_ ((convex_stdSimplex ℝ _).is_linear_image hlin) hx
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by simp [Pi.single_apply]⟩

omit [DecidableEq E] [DecidableEq F] in
/-- Affineness on a simplex passes to smaller simplices. -/
theorem affineOn_combination {g : E → F} {p r : Fin (n + 1) → E}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA0 : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i, ∑ j, A i j = 1) (hr : ∀ i, r i = ∑ j, A i j • p j)
    (hg : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i)) :
    (∀ i, g (r i) = ∑ j, A i j • g (p j)) ∧ convexHull ℝ (Set.range r) ⊆ convexHull ℝ (Set.range p) ∧
      ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • r i) = ∑ i, w i • g (r i) := by
  have hgr : ∀ i, g (r i) = ∑ j, A i j • g (p j) := fun i ↦ by
    rw [hr i, hg _ ⟨hA0 i, hA1 i⟩]
  refine ⟨hgr, convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_convexHull ℝ _),
    fun w hw ↦ ?_⟩
  · rw [hr i]
    exact combination_mem_convexHull (w := A i) ⟨hA0 i, hA1 i⟩ p
  · have hv : w ᵥ* A ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [vecMul, dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (hA0 i j)
      · simp only [vecMul, dotProduct]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hA1, hw.2]
    have heE : ∑ i, w i • r i = ∑ j, (w ᵥ* A) j • p j := by
      simp only [hr, vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    have heF : ∑ i, w i • g (r i) = ∑ j, (w ᵥ* A) j • g (p j) := by
      simp only [hgr, vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [heE, heF, hg _ hv]

omit [DecidableEq E] [DecidableEq F] in
/-- A map that agrees with an affine map on a set is affine on simplices in that set. -/
theorem affineOn_of_eqOn {g : E → F} {a : E →ᴬ[ℝ] F} {s : Set E} {p : Fin (n + 1) → E}
    (hs : Convex ℝ s) (hp : ∀ i, p i ∈ s) (hga : EqOn g a s) :
    ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i) := by
  intro w hw
  have h : ∀ x, a x = a.contLinear x + a 0 := fun x ↦ congrFun a.decomp x
  rw [hga (hs.sum_mem (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦ hp i), h, map_sum,
    ← one_smul ℝ (a 0), ← hw.2, Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hga (hp i), h (p i), smul_add, map_smul]

omit [DecidableEq E] [DecidableEq F] in
/-- An injective map affine on a simplex keeps its vertices affinely independent. -/
theorem affineIndependent_map {g : E → F} {p : Fin (n + 1) → E} (hp : AffineIndependent ℝ p)
    (hinj : InjOn g (convexHull ℝ (Set.range p)))
    (hg : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i)) :
    AffineIndependent ℝ (g ∘ p) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw0
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hw0
  set m : ℝ := (n : ℝ) + 1 with hm
  set t : ℝ := (m * (1 + ∑ i, |w i|))⁻¹ with ht
  have hB : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm0 : 0 < m := by positivity
  have ht0 : 0 < t := by positivity
  let v : Fin (n + 1) → ℝ := fun _ ↦ m⁻¹
  let u : Fin (n + 1) → ℝ := fun i ↦ m⁻¹ + t * w i
  have hv1 : ∑ i, v i = 1 := by
    simp only [v, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm]
    push_cast
    field_simp
  have hu1 : ∑ i, u i = 1 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]
    exact hv1
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ by
    have hi : -w i ≤ 1 + ∑ j, |w j| := by
      linarith [neg_le_abs (w i),
        Finset.single_le_sum (f := fun j ↦ |w j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
    have : t * -w i ≤ m⁻¹ := by
      calc t * -w i ≤ t * (1 + ∑ j, |w j|) := mul_le_mul_of_nonneg_left hi ht0.le
        _ = m⁻¹ := by rw [ht]; field_simp
    simp only [u]
    linarith
  have hu : u ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := ⟨hu0, hu1⟩
  have hv : v ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := ⟨fun _ ↦ by positivity, hv1⟩
  have he : g (∑ i, u i • p i) = g (∑ i, v i • p i) := by
    rw [hg u hu, hg v hv]
    simp only [u, v, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    simp only [Function.comp_apply] at hw0
    rw [hw0, smul_zero, add_zero]
  have huv := weights_eq hp (hu1.trans hv1.symm)
    (hinj (combination_mem_convexHull hu p) (combination_mem_convexHull hv p) he)
  intro i
  simpa [u, v, ht0.ne'] using congrFun huv i

variable {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {K'' : SimplicialComplex ℝ G}
  {ω : K.Orientation n} {ω' : K'.Orientation n} {ω'' : K''.Orientation n} {g : E → F}
  {S : Set E} {ε : ℝ}

/-- A sign passes to smaller sets. -/
theorem HasSign.mono (h : HasSign ω ω' g S ε) {S' : Set E} (hS : S' ⊆ S) :
    HasSign ω ω' g S' ε :=
  fun p c c' hp ↦ h p c c' (hp.trans hS)

/-- Maps that agree have the same sign. -/
theorem HasSign.congr (h : HasSign ω ω' g S ε) {g' : E → F} (he : EqOn g' g S) :
    HasSign ω ω' g' S ε := by
  intro p c c' hp hg hc hc'
  have hpS : ∀ i, p i ∈ S := fun i ↦ hp (subset_convexHull ℝ _ (mem_range_self i))
  refine h p c c' hp (fun w hw ↦ ?_) hc ?_
  · rw [← he (hp (combination_mem_convexHull hw p)), hg w hw]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [he (hpS i)]
  · rwa [show g ∘ p = g' ∘ p from funext fun i ↦ (he (hpS i)).symm]

/-- **The sign is decided on a cover by simplices.** -/
theorem hasSign_of_cover {C : Set (Finset E)} (hC : C.Finite) (hcard : ∀ s ∈ C, s.card ≤ n + 1)
    (hS : S ⊆ ⋃ s ∈ C, convexHull ℝ (s : Set E))
    (h : ∀ s ∈ C, s.card = n + 1 → HasSign ω ω' g (convexHull ℝ (s : Set E)) ε) :
    HasSign ω ω' g S ε := by
  intro p c c' hp hg hc hc'
  by_cases hind : AffineIndependent ℝ p
  · obtain ⟨s, hs, hsc, A, r, hA0, hA1, hA, hr, -, hrs⟩ :=
      exists_common_simplex hC hcard hind (hp.trans hS)
    obtain ⟨hgr, -, hgaff⟩ := affineOn_combination hA0 hA1 hr hg
    have := h s hs hsc r _ _ (convexHull_min (range_subset_iff.2 hrs) (convex_convexHull ℝ _))
      hgaff (hasSignedVolume_combination hc hA0 hA1 hr)
      (hasSignedVolume_combination hc' hA0 hA1 hgr)
    refine nonneg_of_mul_nonneg_right (a := A.det ^ 2) ?_ (sq_pos_of_ne_zero hA)
    linarith [show ε * (A.det * c * (A.det * c')) = A.det ^ 2 * (ε * (c * c')) by ring]
  · simp [not_not.1 fun h0 ↦ hind (hc.ne_zero_iff.1 h0)]

/-- On a simplex with an affine map the sign is that at the vertices. -/
theorem hasSign_of_top {u : Fin (n + 1) → E} {a : E →ᴬ[ℝ] F}
    (hga : EqOn g a (convexHull ℝ ((Finset.univ.image u : Finset E) : Set E))) {d d' : ℝ}
    (hd : ω.HasSignedVolume u d) (hd' : ω'.HasSignedVolume (g ∘ u) d') (h : 0 ≤ ε * (d * d')) :
    HasSign ω ω' g (convexHull ℝ ((Finset.univ.image u : Finset E) : Set E)) ε := by
  intro p c c' hp _ hc hc'
  obtain ⟨M, hM0, hM1, hpM⟩ := exists_coords u (p := p)
    fun i ↦ hp (subset_convexHull ℝ _ (mem_range_self i))
  have hgu := affineOn_of_eqOn (convex_convexHull ℝ _)
    (fun i ↦ subset_convexHull ℝ _ (Finset.mem_coe.2
      (Finset.mem_image_of_mem u (Finset.mem_univ i)))) hga
  rw [Orientation.HasSignedVolume.unique hc (hasSignedVolume_combination hd hM0 hM1 hpM),
    Orientation.HasSignedVolume.unique hc' (hasSignedVolume_combination hd' hM0 hM1
      (affineOn_combination hM0 hM1 hpM hgu).1)]
  nlinarith [mul_nonneg (sq_nonneg M.det) h]

/-- A sign is determined by one simplex with nonzero volumes. -/
theorem HasSign.eq_of_ne_zero {ε' : ℝ} (h : HasSign ω ω' g S ε) (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) {p : Fin (n + 1) → E} {c c' : ℝ}
    (hp : convexHull ℝ (Set.range p) ⊆ S)
    (hg : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i))
    (hc : ω.HasSignedVolume p c) (hc' : ω'.HasSignedVolume (g ∘ p) c')
    (h' : 0 < ε' * (c * c')) : ε = ε' := by
  have := h p c c' hp hg hc hc'
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | rfl | linarith

/-- The inverse has the same sign. -/
theorem HasSign.symm (h : HasSign ω ω' g S ε) {g' : F → E} {S' : Set F} (hmap : MapsTo g' S' S)
    (hinv : ∀ y ∈ S', g (g' y) = y) : HasSign ω' ω g' S' ε := by
  intro p c c' hp hg hc hc'
  have hps : ∀ i, g (g' (p i)) = p i := fun i ↦
    hinv _ (hp (subset_convexHull ℝ _ (mem_range_self i)))
  refine (mul_comm c' c) ▸ h (g' ∘ p) c' c (fun x hx ↦ ?_) (fun w hw ↦ ?_) hc' ?_
  · obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_of_mem_convexHull hx
    simp only [Function.comp_apply]
    rw [← hg w hw]
    exact hmap (hp (combination_mem_convexHull hw p))
  · simp only [Function.comp_apply]
    rw [← hg w hw, hinv _ (hp (combination_mem_convexHull hw p))]
    simp only [hps]
  · rwa [show g ∘ (g' ∘ p) = p from funext hps]

/-- **Signs multiply.**  On finite complexes of dimension at most `n`, where `g` and `h` are
affine on the simplices and `g` is injective, the sign of `h ∘ g` is the product. -/
theorem HasSign.comp {δ : ℝ} {h : F → G} {S' : Set F} {C : Set (Finset E)} {D : Set (Finset F)}
    (hg : HasSign ω ω' g S ε) (hh : HasSign ω' ω'' h S' δ) (hmap : MapsTo g S S')
    (hinj : InjOn g S) (hC : C.Finite) (hCc : ∀ s ∈ C, s.card ≤ n + 1)
    (hCS : S ⊆ ⋃ s ∈ C, convexHull ℝ (s : Set E))
    (hCa : ∀ s ∈ C, ∃ a : E →ᴬ[ℝ] F, EqOn g a (convexHull ℝ (s : Set E)))
    (hD : D.Finite) (hDc : ∀ s ∈ D, s.card ≤ n + 1)
    (hDS : S' ⊆ ⋃ s ∈ D, convexHull ℝ (s : Set F))
    (hDa : ∀ s ∈ D, ∃ b : F →ᴬ[ℝ] G, EqOn h b (convexHull ℝ (s : Set F)))
    (hK' : ∀ s ∈ D, ∃ t ∈ K'.faces, t.card ≤ n + 1 ∧ (s : Set F) ⊆ convexHull ℝ (t : Set F)) :
    HasSign ω ω'' (h ∘ g) S (ε * δ) := by
  intro p c c'' hp haff hc hc''
  by_cases hind : AffineIndependent ℝ p
  swap
  · simp [not_not.1 fun h0 ↦ hind (hc.ne_zero_iff.1 h0)]
  -- a simplex on which `g` is affine
  obtain ⟨s, hs, -, A, r, hA0, hA1, hA, hr, hri, hrs⟩ :=
    exists_common_simplex hC hCc hind (hp.trans hCS)
  obtain ⟨hhgr, hrp, hhgaff⟩ := affineOn_combination hA0 hA1 hr haff
  obtain ⟨a, ha⟩ := hCa s hs
  have hgr := affineOn_of_eqOn (convex_convexHull ℝ _) hrs ha
  have hrS : convexHull ℝ (Set.range r) ⊆ S := hrp.trans hp
  have hgS : convexHull ℝ (Set.range (g ∘ r)) ⊆ S' := fun y hy ↦ by
    obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_of_mem_convexHull hy
    simp only [Function.comp_apply, ← hgr w hw]
    exact hmap (hrS (combination_mem_convexHull hw r))
  -- a simplex inside its image on which `h` is affine
  obtain ⟨t, ht, htc, B, q, hB0, hB1, hB, hq, hqi, hqt⟩ :=
    exists_common_simplex hD hDc (affineIndependent_map hri (hinj.mono hrS) hgr) (hgS.trans hDS)
  obtain ⟨b, hb⟩ := hDa t ht
  set r' : Fin (n + 1) → E := fun i ↦ ∑ j, B i j • r j with hr'
  obtain ⟨hgr', hr'r, hgaff'⟩ := affineOn_combination (r := r') hB0 hB1 (fun i ↦ rfl) hgr
  obtain ⟨hhgr', -, -⟩ := affineOn_combination (r := r') hB0 hB1 (fun i ↦ rfl) hhgaff
  have hgq : g ∘ r' = q := funext fun i ↦ by rw [Function.comp_apply, hgr' i, hq i]; rfl
  have hc₁ := hasSignedVolume_combination (r := r') (hasSignedVolume_combination hc hA0 hA1 hr)
    hB0 hB1 fun i ↦ rfl
  have hc₂ := hasSignedVolume_combination (r := (h ∘ g) ∘ r')
    (hasSignedVolume_combination (r := (h ∘ g) ∘ r) hc'' hA0 hA1 hhgr) hB0 hB1 hhgr'
  obtain ⟨t₀, ht₀, ht₀c, htt⟩ := hK' t ht
  obtain ⟨d, hd⟩ : ∃ d, ω'.HasSignedVolume q d := by
    have hcard : t₀.card = n + 1 := by
      refine le_antisymm ht₀c ?_
      have hsub : ∀ i, q i ∈ convexHull ℝ (t₀ : Set F) := fun i ↦
        convexHull_min htt (convex_convexHull ℝ _) (hqt i)
      have hind' : AffineIndependent ℝ ((↑) : ↥(Finset.univ.image q) → F) := by
        have hrange := hqi.range
        rw [show Set.range q = ((Finset.univ.image q : Finset F) : Set F) by simp] at hrange
        exact hrange
      have := hind'.card_le_card_of_subset_affineSpan (t := t₀) fun z hz ↦ by
        simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hz
        obtain ⟨i, rfl⟩ := hz
        exact convexHull_subset_affineSpan _ (hsub i)
      simpa [Finset.card_image_of_injective _ hqi.injective] using this
    exact exists_hasSignedVolume ω' ht₀ hcard fun i ↦
      convexHull_min htt (convex_convexHull ℝ _) (hqt i)
  have hd0 : d ≠ 0 := (hd).ne_zero_iff.2 hqi
  have h₁ := hg r' _ d (hr'r.trans hrS) hgaff' hc₁ (hgq.symm ▸ hd)
  have h₂ := hh q d _ ((convexHull_min (range_subset_iff.2 fun i ↦ by
      rw [hq i]; exact combination_mem_convexHull (w := B i) ⟨hB0 i, hB1 i⟩ _)
        (convex_convexHull ℝ _)).trans hgS)
    (affineOn_of_eqOn (convex_convexHull ℝ _) hqt hb) hd
    (show ω''.HasSignedVolume (h ∘ q) _ by rw [← hgq]; exact hc₂)
  refine nonneg_of_mul_nonneg_right (a := d ^ 2 * (B.det * A.det) ^ 2) ?_
    (mul_pos (sq_pos_of_ne_zero hd0) (sq_pos_of_ne_zero (mul_ne_zero hB hA)))
  calc (0 : ℝ) ≤ ε * (B.det * (A.det * c) * d) * (δ * (d * (B.det * (A.det * c'')))) :=
        mul_nonneg h₁ h₂
    _ = d ^ 2 * (B.det * A.det) ^ 2 * (ε * δ * (c * c'')) := by ring

end HandleCalculus
