/-
Tests for the gluing map of a Heegaard splitting.
-/
import Canon.Published3.Heegaard.GluingMap
import Canon.Lemmas.Checks.HeegaardSplitting
import Canon.Lemmas.Links3.Heegaard.HandlebodyDouble
import Canon.Lemmas.Manifold3.HeegaardGluing
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Topology.GluedSpace
import Canon.Manifold3.LensSpace
import Canon.WRT.HeegaardSplitting

/-!
# Tests for `Published3.Heegaard.IsGluingMap`

The gluing map in terms of the two embeddings, its uniqueness and existence, the exchange and the
change of the parametrisations, and the space that a gluing map determines. Links with
`Manifold3.IsHeegaardSplitting` and with the gluing map in `WRT.HeegaardSplitting`. Examples: the
double of a handlebody, also with one handlebody turned, and the lens spaces.
-/

namespace Published3.Heegaard

open Manifold3 Set Topology Metric

section Properties

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {φ₁ φ₂ : handlebody g → M}
  {S : frontier (handlebody g) ≃ₜ frontier (handlebody g)}

/-- In a Hausdorff space, `S` is the gluing map of `φ₁` and `φ₂` exactly when these are embeddings
that cover the space, the first meets the second in boundary points only, and `φ₂ (S x) = φ₁ x`
for every boundary point `x`. -/
theorem isGluingMap_iff [T2Space M] :
    IsGluingMap φ₁ φ₂ S ↔ (IsEmbedding φ₁ ∧ IsEmbedding φ₂) ∧ range φ₁ ∪ range φ₂ = univ ∧
      (∀ x, φ₁ x ∈ range φ₂ → (x : ℂ × ℝ) ∈ frontier (handlebody g)) ∧
        ∀ x, φ₂ (boundaryPoint (S x)) = φ₁ (boundaryPoint x) := by
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  constructor
  · rintro ⟨hq, hi, hj, hp⟩
    have hc₁ : Continuous φ₁ := hq.continuous.comp continuous_inl
    have hc₂ : Continuous φ₂ := hq.continuous.comp continuous_inr
    refine ⟨⟨(hc₁.isClosedEmbedding hi).isEmbedding, (hc₂.isClosedEmbedding hj).isEmbedding⟩,
      ?_, ?_, fun x => ((hp (boundaryPoint x) (boundaryPoint (S x))).2 ⟨x.2, rfl⟩).symm⟩
    · rw [← Sum.elim_range, hq.surjective.range_eq]
    · rintro x ⟨y, hy⟩
      exact ((hp x y).1 hy.symm).1
  · rintro ⟨⟨h₁, h₂⟩, hu, hf, hS⟩
    refine ⟨IsQuotientMap.of_surjective_continuous ?_ (h₁.continuous.sumElim h₂.continuous),
      h₁.injective, h₂.injective, fun x y => ⟨fun h => ?_, ?_⟩⟩
    · rw [← range_eq_univ, Sum.elim_range, hu]
    · have hx := hf x ⟨y, h.symm⟩
      refine ⟨hx, ?_⟩
      have e : boundaryPoint (S ⟨x, hx⟩) = y := h₂.injective ((hS ⟨x, hx⟩).trans h)
      rw [← e]
      rfl
    · rintro ⟨hx, h⟩
      have e : boundaryPoint (S ⟨x, hx⟩) = y := Subtype.ext h
      rw [← e]
      exact (hS ⟨x, hx⟩).symm

/-- Two parametrised handlebodies have at most one gluing map. -/
theorem isGluingMap_unique {S' : frontier (handlebody g) ≃ₜ frontier (handlebody g)}
    (h : IsGluingMap φ₁ φ₂ S) (h' : IsGluingMap φ₁ φ₂ S') : S = S' := by
  ext1 x
  have h1 := (h.inl_eq_inr_iff (boundaryPoint x) (boundaryPoint (S x))).2 ⟨x.2, rfl⟩
  obtain ⟨_, h2⟩ := (h'.inl_eq_inr_iff _ _).1 h1
  exact Subtype.ext h2.symm

/-- When the two handlebodies are exchanged, the gluing map is replaced by its inverse. -/
theorem isGluingMap_symm_iff : IsGluingMap φ₂ φ₁ S.symm ↔ IsGluingMap φ₁ φ₂ S := by
  have key : ∀ {φ₁ φ₂ : handlebody g → M}
      {S : frontier (handlebody g) ≃ₜ frontier (handlebody g)},
      IsGluingMap φ₁ φ₂ S → IsGluingMap φ₂ φ₁ S.symm := by
    rintro φ₁ φ₂ S ⟨hq, hi, hj, hp⟩
    refine ⟨?_, hj, hi, fun x y => ?_⟩
    · have e : Sum.elim φ₂ φ₁ = Sum.elim φ₁ φ₂ ∘ Homeomorph.sumComm _ _ := by
        ext x
        cases x <;> rfl
      rw [e]
      exact hq.comp (Homeomorph.isQuotientMap _)
    · rw [eq_comm]
      refine (hp y x).trans ⟨?_, ?_⟩
      · rintro ⟨hy, h⟩
        have hx : (x : ℂ × ℝ) ∈ frontier (handlebody g) := h ▸ (S ⟨y, hy⟩).2
        refine ⟨hx, ?_⟩
        have : S ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext h
        rw [← this, S.symm_apply_apply]
      · rintro ⟨hx, h⟩
        have hy : (y : ℂ × ℝ) ∈ frontier (handlebody g) := h ▸ (S.symm ⟨x, hx⟩).2
        refine ⟨hy, ?_⟩
        have : S.symm ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext h
        rw [← this, S.apply_symm_apply]
  exact ⟨fun h => by simpa using key h, key⟩

/-- When the two handlebodies are parametrised anew by homeomorphisms `a` and `b` of the standard
handlebody, the new gluing map is `b⁻¹ S a`. -/
theorem isGluingMap_comp (h : IsGluingMap φ₁ φ₂ S) (a b : handlebody g ≃ₜ handlebody g)
    (a' b' : frontier (handlebody g) ≃ₜ frontier (handlebody g))
    (ha : ∀ x, a (boundaryPoint x) = boundaryPoint (a' x))
    (hb : ∀ x, b (boundaryPoint x) = boundaryPoint (b' x)) :
    IsGluingMap (φ₁ ∘ a) (φ₂ ∘ b) ((a'.trans S).trans b'.symm) := by
  have hfr : ∀ x : handlebody g, (a x : ℂ × ℝ) ∈ frontier (handlebody g) →
      (x : ℂ × ℝ) ∈ frontier (handlebody g) := fun x hx => by
    have h1 : a (boundaryPoint (a'.symm ⟨a x, hx⟩)) = a x := by
      rw [ha, a'.apply_symm_apply]
      rfl
    rw [← a.injective h1]
    exact (a'.symm _).2
  refine ⟨?_, h.injective_inl.comp a.injective, h.injective_inr.comp b.injective, fun x y => ?_⟩
  · have e : Sum.elim (φ₁ ∘ a) (φ₂ ∘ b) = Sum.elim φ₁ φ₂ ∘ a.sumCongr b := by
      ext x
      cases x <;> rfl
    rw [e]
    exact h.isQuotientMap.comp (Homeomorph.isQuotientMap _)
  · refine (h.inl_eq_inr_iff (a x) (b y)).trans ⟨?_, ?_⟩
    · rintro ⟨hx, hxy⟩
      refine ⟨hfr x hx, ?_⟩
      have e1 : a' ⟨x, hfr x hx⟩ = ⟨a x, hx⟩ :=
        Subtype.ext (congrArg Subtype.val (ha ⟨x, hfr x hx⟩)).symm
      have e2 : b (boundaryPoint (b'.symm (S ⟨a x, hx⟩))) = b y := by
        rw [hb, b'.apply_symm_apply]
        exact Subtype.ext hxy
      rw [← b.injective e2, Homeomorph.trans_apply, Homeomorph.trans_apply, e1]
      rfl
    · rintro ⟨hx, hxy⟩
      have e1 : a x = boundaryPoint (a' ⟨x, hx⟩) := ha ⟨x, hx⟩
      have e2 : boundaryPoint (b'.symm (S (a' ⟨x, hx⟩))) = y := Subtype.ext hxy
      refine ⟨e1 ▸ (a' _).2, ?_⟩
      rw [← e2, hb, b'.apply_symm_apply]
      have e3 : (⟨a x, e1 ▸ (a' ⟨x, hx⟩).2⟩ : frontier (handlebody g)) = a' ⟨x, hx⟩ :=
        Subtype.ext (congrArg (fun z : handlebody g => (z : ℂ × ℝ)) e1)
      rw [e3]
      rfl

/-- Every homeomorphism of the boundary surface is a gluing map. -/
theorem exists_isGluingMap (S : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    IsGluingMap (GluedSpace.inl boundaryPoint (boundaryPoint ∘ S))
      (GluedSpace.inr boundaryPoint (boundaryPoint ∘ S)) S := by
  have hi : Function.Injective (boundaryPoint (g := g)) := fun x y h =>
    Subtype.ext (congrArg (fun z : handlebody g => (z : ℂ × ℝ)) h)
  have hj : Function.Injective (boundaryPoint ∘ S) := hi.comp S.injective
  refine ⟨?_, GluedSpace.inl_injective hi hj, GluedSpace.inr_injective hi hj, fun x y => ?_⟩
  · have e : Sum.elim (GluedSpace.inl boundaryPoint (boundaryPoint ∘ S))
        (GluedSpace.inr boundaryPoint (boundaryPoint ∘ S)) = GluedSpace.mk _ _ := by
      ext x
      cases x <;> rfl
    rw [e]
    exact GluedSpace.isQuotientMap_mk
  · refine (GluedSpace.inl_eq_inr_iff hi hj).trans ⟨?_, ?_⟩
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨z.2, rfl⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, rfl, Subtype.ext h.symm⟩

/-- The gluing map determines the space together with the two handlebodies, up to
homeomorphism. -/
theorem exists_homeomorph_of_isGluingMap {N : Type*} [TopologicalSpace N]
    {ψ₁ ψ₂ : handlebody g → N} (h : IsGluingMap φ₁ φ₂ S) (h' : IsGluingMap ψ₁ ψ₂ S) :
    ∃ e : M ≃ₜ N, (∀ x, e (φ₁ x) = ψ₁ x) ∧ ∀ x, e (φ₂ x) = ψ₂ x := by
  have key : ∀ p q, Sum.elim φ₁ φ₂ p = Sum.elim φ₁ φ₂ q ↔
      Sum.elim ψ₁ ψ₂ p = Sum.elim ψ₁ ψ₂ q := by
    rintro (x | x) (y | y)
    · exact (h.injective_inl.eq_iff (a := x) (b := y)).trans
        (h'.injective_inl.eq_iff (a := x) (b := y)).symm
    · exact (h.inl_eq_inr_iff x y).trans (h'.inl_eq_inr_iff x y).symm
    · exact eq_comm.trans (((h.inl_eq_inr_iff y x).trans (h'.inl_eq_inr_iff y x).symm).trans
        eq_comm)
    · exact (h.injective_inr.eq_iff (a := x) (b := y)).trans
        (h'.injective_inr.eq_iff (a := x) (b := y)).symm
  exact ⟨h.isQuotientMap.homeomorphOfKerEq h'.isQuotientMap key,
    fun x => h.isQuotientMap.homeomorphOfKerEq_apply h'.isQuotientMap key (Sum.inl x),
    fun x => h.isQuotientMap.homeomorphOfKerEq_apply h'.isQuotientMap key (Sum.inr x)⟩

/-- The glued space is a Hausdorff space. -/
theorem t2Space_of_isGluingMap (h : IsGluingMap φ₁ φ₂ S) : T2Space M := by
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have hi : IsClosedEmbedding (boundaryPoint (g := g)) :=
    IsClosedEmbedding.inclusion (isCompact_handlebody g).isClosed.frontier_subset
      (isClosed_frontier.preimage continuous_subtype_val)
  obtain ⟨e, -⟩ := exists_homeomorph_of_isGluingMap h (exists_isGluingMap S)
  have := GluedSpace.t2Space hi (hi.comp S.isClosedEmbedding)
  exact e.symm.t2Space

/-- The images of the two handlebodies form a Heegaard splitting. -/
theorem isHeegaardSplitting_of_isGluingMap [T2Space M] (h : IsGluingMap φ₁ φ₂ S) :
    IsHeegaardSplitting g (range φ₁) (range φ₂) :=
  Checks.HeegaardSplitting.isHeegaardSplitting_iff_exists_isGluing.2
    ⟨S, _, ⟨h.isQuotientMap, h.injective_inl, h.injective_inr, h.inl_eq_inr_iff⟩, rfl, rfl⟩

/-- The Heegaard splittings of genus `g` of a Hausdorff space are the pairs of images of two
parametrised handlebodies with a gluing map. -/
theorem isHeegaardSplitting_iff_exists_isGluingMap [T2Space M] {H₁ H₂ : Set M} :
    IsHeegaardSplitting g H₁ H₂ ↔ ∃ (φ₁ φ₂ : handlebody g → M)
      (S : frontier (handlebody g) ≃ₜ frontier (handlebody g)),
        IsGluingMap φ₁ φ₂ S ∧ range φ₁ = H₁ ∧ range φ₂ = H₂ := by
  rw [Checks.HeegaardSplitting.isHeegaardSplitting_iff_exists_isGluing]
  constructor
  · rintro ⟨S, p, ⟨hq, hi, hj, hp⟩, h₁, h₂⟩
    exact ⟨p ∘ Sum.inl, p ∘ Sum.inr, S, ⟨by rwa [Sum.elim_comp_inl_inr], hi, hj, hp⟩, h₁, h₂⟩
  · rintro ⟨φ₁, φ₂, S, ⟨hq, hi, hj, hp⟩, h₁, h₂⟩
    exact ⟨S, _, ⟨hq, hi, hj, hp⟩, h₁, h₂⟩

end Properties

section Embeddings

/-- Two embeddings of the standard handlebody that cover a Hausdorff space and meet exactly in
their boundary surfaces have a gluing map. -/
theorem exists_isGluingMap_of_isEmbedding {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {φ₁ φ₂ : handlebody g → M} (h₁ : IsEmbedding φ₁) (h₂ : IsEmbedding φ₂)
    (hu : range φ₁ ∪ range φ₂ = univ)
    (hf₁ : ∀ x, φ₁ x ∈ range φ₂ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g))
    (hf₂ : ∀ x, φ₂ x ∈ range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    ∃ S, IsGluingMap φ₁ φ₂ S := by
  obtain ⟨S, hS⟩ := exists_gluing_homeomorph h₁ h₂ hf₁ hf₂
  exact ⟨((boundaryHomeo g).trans S).trans (boundaryHomeo g).symm,
    isGluingMap_iff.2 ⟨⟨h₁, h₂⟩, hu, fun x => (hf₁ x).1, fun x => hS (boundaryHomeo g x)⟩⟩

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J (⊤ : ℕ∞) F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The map `gluing` of a splitting of the three-sphere in the sense of `WRT.HeegaardSplitting` is
the gluing map of its two embeddings. -/
theorem isGluingMap_iff_gluing (s : WRT.HeegaardSplitting oF g)
    (S : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    IsGluingMap s.fstEmbedding s.sndEmbedding S ↔
      ∀ x, s.gluing ⟨boundaryPoint x, x.2⟩ = ⟨boundaryPoint (S x), (S x).2⟩ := by
  rw [isGluingMap_iff]
  constructor
  · rintro ⟨-, -, -, h⟩ x
    refine Subtype.ext (s.isEmbedding_sndEmbedding.injective ?_)
    rw [s.sndEmbedding_gluing]
    exact (h x).symm
  · intro h
    refine ⟨⟨s.isEmbedding_fstEmbedding, s.isEmbedding_sndEmbedding⟩, s.range_union_range,
      fun x hx => (s.fstEmbedding_mem_range_iff x).1 hx, fun x => ?_⟩
    have h1 := s.sndEmbedding_gluing ⟨boundaryPoint x, x.2⟩
    rw [h] at h1
    exact h1

end Embeddings

section Examples

/-- The double of the standard handlebody is glued by the identity, and by nothing else. -/
theorem isGluingMap_double_iff (g : ℕ)
    (S : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    IsGluingMap (doubleSheet g 1 (by simp)) (doubleSheet g (-1) (by simp)) S ↔
      S = Homeomorph.refl _ := by
  have key : IsGluingMap (doubleSheet g 1 (by simp)) (doubleSheet g (-1) (by simp))
      (Homeomorph.refl (frontier (handlebody g))) :=
    isGluingMap_iff.2 ⟨⟨isEmbedding_doubleSheet _ _ _, isEmbedding_doubleSheet _ _ _⟩,
      range_doubleSheet_union _ _ _,
      fun x ⟨y, hy⟩ => ((doubleSheet_eq_iff _ _ _ x y).1 hy.symm).2,
      fun x => ((doubleSheet_eq_iff _ _ _ _ _).2 ⟨rfl, x.2⟩).symm⟩
  exact ⟨fun h => isGluingMap_unique h key, fun h => h ▸ key⟩

/-- If the first sheet of the double is turned by a symmetry `e` of the standard handlebody, for
example by a quarter turn of the solid cylinder in genus zero, the gluing map is the restriction of
`e`. -/
theorem isGluingMap_double_turned (g : ℕ) (e : ℂ × ℝ ≃ₜ ℂ × ℝ)
    (he : ∀ x, x ∈ handlebody g ↔ e x ∈ handlebody g) :
    ∃ S, IsGluingMap (fun x => doubleSheet g 1 (by simp) ⟨e x, (he x).1 x.2⟩)
      (doubleSheet g (-1) (by simp)) S ∧ ∀ x, (S x : ℂ × ℝ) = e x := by
  have hp : e ⁻¹' handlebody g = handlebody g := (Set.ext he).symm
  have hfr : ∀ x, x ∈ frontier (handlebody g) ↔ e x ∈ frontier (handlebody g) := fun x => by
    rw [← mem_preimage, e.preimage_frontier, hp]
  exact ⟨_, isGluingMap_comp ((isGluingMap_double_iff g _).2 rfl) (e.subtype he)
    (Homeomorph.refl _) (e.subtype hfr) (Homeomorph.refl _) (fun _ => rfl) (fun _ => rfl),
    fun _ => rfl⟩

/-- The lens space `L(p, q)` is glued from two solid tori by the homeomorphism
`(s, t) ↦ (s ^ (-q) t ^ k, s ^ p t ^ r)` of the boundary torus, where `q r + k p = 1`. The meridian
`t = 1` of the first solid torus goes to a curve that runs `p` times around the second. -/
theorem exists_isGluingMap_lensSpace (c : handlebody 1 ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (hc : ∀ x : handlebody 1, (x : ℂ × ℝ) ∈ frontier (handlebody 1) ↔ ‖((c x).1 : ℂ)‖ = 1)
    {p : ℕ} (hp : 0 < p) {q r k : ℤ} (h : q * r + k * p = 1) :
    ∃ (φ₁ φ₂ : handlebody 1 → LensSpace p q)
      (S : frontier (handlebody 1) ≃ₜ frontier (handlebody 1)), IsGluingMap φ₁ φ₂ S ∧
        ∀ x (s t : Circle), ((c (boundaryPoint x)).1 : ℂ) = s → (c (boundaryPoint x)).2 = t →
          ((c (boundaryPoint (S x))).1 : ℂ) = (s ^ (-q) * t ^ k : Circle) ∧
            (c (boundaryPoint (S x))).2 = s ^ p * t ^ r := by
  have hq : IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have hfib : ∀ x y, LensSpace.mk p q x = LensSpace.mk p q y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * Real.pi / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun _ _ => Quotient.eq (r := lensSetoid p q)
  have hr : q * r ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨k, by linarith⟩
  obtain ⟨e₁, he₁⟩ := ComplexSphere.exists_homeomorph_solidTorus_apply hq hζ hp.ne' hr hfib
  obtain ⟨e₂, he₂⟩ := ComplexSphere.exists_homeomorph_solidTorus_swap_apply hq hζ hp.ne' hr hfib
  have hT : T2Space (LensSpace p q) :=
    ComplexSphere.t2Space_of_cyclic hq hζ.pow_eq_one hp hfib
  let φ₁ : handlebody 1 → LensSpace p q := fun x => e₁.symm (c x)
  let φ₂ : handlebody 1 → LensSpace p q := fun x => e₂.symm (c x)
  have hr₁ : range φ₁ = LensSpace.mk p q '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
    have e : φ₁ = Subtype.val ∘ (c.trans e₁.symm) := rfl
    rw [e, range_comp, Homeomorph.range_coe, image_univ, Subtype.range_coe]
  have hr₂ : range φ₂ = LensSpace.mk p q '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := by
    have e : φ₂ = Subtype.val ∘ (c.trans e₂.symm) := rfl
    rw [e, range_comp, Homeomorph.range_coe, image_univ, Subtype.range_coe]
  have hs₁ : ∀ x, ∃ (y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
      (hy : ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖),
      φ₁ x = LensSpace.mk p q y ∧ c x = ComplexSphere.toSolidTorus p r ⟨y, hy⟩ := fun x => by
    obtain ⟨y, hy, hxy⟩ := (e₁.symm (c x)).2
    refine ⟨y, hy, hxy.symm, ?_⟩
    rw [← he₁ y hy, ← e₁.apply_symm_apply (c x)]
    exact congrArg e₁ (Subtype.ext hxy.symm)
  have hs₂ : ∀ x, ∃ (y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
      (hy : ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖),
      φ₂ x = LensSpace.mk p q y ∧
        c x = ComplexSphere.toSolidTorus p q ⟨ComplexSphere.swap y, hy⟩ := fun x => by
    obtain ⟨y, hy, hxy⟩ := (e₂.symm (c x)).2
    refine ⟨y, hy, hxy.symm, ?_⟩
    rw [← he₂ y hy, ← e₂.apply_symm_apply (c x)]
    exact congrArg e₂ (Subtype.ext hxy.symm)
  have hf₁ : ∀ x, φ₁ x ∈ range φ₂ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody 1) := fun x => by
    obtain ⟨y, hy, h1, h2⟩ := hs₁ x
    rw [h1, hr₂, ComplexSphere.mem_image_setOf_norm_le_iff hfib, hc, h2,
      ComplexSphere.norm_toSolidTorus_fst, ComplexSphere.sqrt_two_mul_norm_eq_one_iff]
    exact ⟨fun h => le_antisymm hy h, fun h => h.ge⟩
  have hf₂ : ∀ x, φ₂ x ∈ range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody 1) := fun x => by
    obtain ⟨y, hy, h1, h2⟩ := hs₂ x
    have h3 : LensSpace.mk p q y ∈ range φ₁ ↔
        ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      rw [hr₁]
      refine ⟨?_, fun h => ⟨y, h, rfl⟩⟩
      rintro ⟨z, hz, hzy⟩
      obtain ⟨h4, h5⟩ := ComplexSphere.norm_eq_of_cyclic hfib hzy
      rw [h4, h5]
      exact hz
    have h6 := ComplexSphere.sqrt_two_mul_norm_eq_one_iff (ComplexSphere.swap y)
    rw [h1, h3, hc, h2, ComplexSphere.norm_toSolidTorus_fst, h6, ComplexSphere.swap_zero,
      ComplexSphere.swap_one]
    exact ⟨fun h => le_antisymm hy h, fun h => h.ge⟩
  have hu : range φ₁ ∪ range φ₂ = univ := by
    rw [hr₁, hr₂]
    exact ComplexSphere.image_union_image_eq_univ hq.surjective
  obtain ⟨S, hS⟩ := exists_isGluingMap_of_isEmbedding
    (IsEmbedding.subtypeVal.comp (c.trans e₁.symm).isEmbedding)
    (IsEmbedding.subtypeVal.comp (c.trans e₂.symm).isEmbedding) hu hf₁ hf₂
  refine ⟨φ₁, φ₂, S, hS, fun x s t hs ht => ?_⟩
  have h3 : φ₂ (boundaryPoint (S x)) = φ₁ (boundaryPoint x) := (isGluingMap_iff.1 hS).2.2.2 x
  obtain ⟨y, hy, h1, h2⟩ := hs₁ (boundaryPoint x)
  have hn : √2 * ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
    rw [← ComplexSphere.norm_toSolidTorus_fst p r ⟨y, hy⟩, ← h2, ← hc]
    exact x.2
  have hn' := (ComplexSphere.sqrt_two_mul_norm_eq_one_iff y).1 hn
  have h4 : c (boundaryPoint (S x)) =
      ComplexSphere.toSolidTorus p q ⟨ComplexSphere.swap y, hn'.ge⟩ := by
    rw [← he₂ y hn'.ge, ← e₂.apply_symm_apply (c (boundaryPoint (S x)))]
    exact congrArg e₂ (Subtype.ext (h3.trans h1))
  obtain ⟨u, hu⟩ : ∃ u, u = ComplexSphere.direction ⟨y, hy⟩ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ComplexSphere.direction ⟨ComplexSphere.swap y, hn'.ge⟩ := ⟨_, rfl⟩
  have hu1 : ((√2 : ℝ) : ℂ) * (y : EuclideanSpace ℂ (Fin 2)) 1 = u := by
    rw [← ComplexSphere.norm_mul_direction ⟨y, hy⟩, ← hu, ← mul_assoc, ← Complex.ofReal_mul,
      ← hn', hn, Complex.ofReal_one, one_mul]
  have hv1 : ((√2 : ℝ) : ℂ) * (y : EuclideanSpace ℂ (Fin 2)) 0 = v := by
    have h5 := ComplexSphere.norm_mul_direction ⟨ComplexSphere.swap y, hn'.ge⟩
    rw [← hv, ComplexSphere.swap_one] at h5
    rw [← h5, ← mul_assoc, ← Complex.ofReal_mul, hn, Complex.ofReal_one, one_mul]
  have hs' : s = v * u ^ (-r) := by
    refine Circle.ext ?_
    rw [← hs, h2, ComplexSphere.coe_toSolidTorus_fst, hv1, ← hu, Circle.coe_mul]
  have ht' : t = u ^ p := by
    rw [← ht, h2, ComplexSphere.toSolidTorus_snd, ← hu]
  refine ⟨?_, ?_⟩
  · rw [h4, ComplexSphere.coe_toSolidTorus_fst, ComplexSphere.swap_zero, hu1, ← hv,
      ← Circle.coe_mul, hs', ht']
    congr 1
    rw [mul_zpow, ← zpow_mul, ← zpow_natCast u p, ← zpow_mul, mul_assoc, ← zpow_add, mul_comm u]
    congr 1
    have e : -r * -q + p * k = 1 := by linarith
    rw [e, zpow_one]
  · rw [h4, ComplexSphere.toSolidTorus_snd, ← hv, hs', ht', mul_pow, mul_assoc]
    have e : (u ^ (-r)) ^ p * (u ^ p) ^ r = 1 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
      have : -r * (p : ℤ) + p * r = 0 := by ring
      rw [this, zpow_zero]
    rw [e, mul_one]

end Examples

end Published3.Heegaard
