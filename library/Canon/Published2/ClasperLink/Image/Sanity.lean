/-
Tests for the image of a link with arcs under a diffeomorphism.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Clasper.Link
import Canon.Published2.ClasperLink.Image

/-!
# Tests for images of links with arcs

The image is functorial in the diffeomorphism, its set of points is the image of that of the link,
and equivalent links have equivalent images.  A diffeomorphism that ends an isotopy which fixes the
marked points carries every link to an equivalent one.  The reflection carries the left trefoil to
the right trefoil, and a diffeomorphism of a surface carries a braid over the surface to the braid
over the moved points.
-/

namespace Published2.ClasperLink.ImageSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {a c : ℕ} {P : Fin a × Bool → M} {P' : Fin a × Bool → M'} {P'' : Fin a × Bool → M''}

/-- The identity carries a link to itself. -/
theorem image_refl [IsManifold I ∞ M] [T2Space M] (γ : Clasper.Link I M P c) :
    image γ (Diffeomorph.refl I M ∞) (fun _ => rfl) = γ := rfl

/-- The image under a composite is the image of the image. -/
theorem image_trans [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] [IsManifold I'' ∞ M'']
    [T2Space M''] (γ : Clasper.Link I M P c) (φ : M ≃ₘ⟮I, I'⟯ M') (h : ∀ e, φ (P e) = P' e)
    (ψ : M' ≃ₘ⟮I', I''⟯ M'') (h' : ∀ e, ψ (P' e) = P'' e) :
    image γ (φ.trans ψ) (fun e => (congrArg ψ (h e)).trans (h' e)) = image (image γ φ h) ψ h' := rfl

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] {γ γ' : Clasper.Link I M P c}
  {φ : M ≃ₘ⟮I, I'⟯ M'} {h : ∀ e, φ (P e) = P' e}

/-- The points of the image are the images of the points of the link. -/
theorem carrier_image : (image γ φ h).carrier = φ '' γ.carrier := by
  ext x
  simp only [Clasper.Link.mem_carrier, Set.mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, s, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, s, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, rfl⟩
    · exact Or.inr ⟨j, s, rfl⟩

/-- Equivalent links have equivalent images. -/
theorem equivalent_image (hγ : γ.Equivalent γ') : (image γ φ h).Equivalent (image γ' φ h) := by
  obtain ⟨ψ, hψ, h0, hfix, harc, hcirc⟩ := hγ
  refine ⟨fun t => (φ.symm.trans (ψ t)).trans φ, ?_, ?_, fun t e => ?_, fun i => ?_, fun j => ?_⟩
  · exact φ.contMDiff.comp (hψ.comp (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)))
  · ext x
    show φ (ψ 0 (φ.symm x)) = x
    rw [h0]
    exact φ.apply_symm_apply x
  · show φ (ψ t (φ.symm (P' e))) = P' e
    rw [← h, φ.symm_apply_apply, hfix]
  · obtain ⟨f, hf, hf'⟩ := harc i
    refine ⟨f, hf, fun t => ?_⟩
    show φ (γ'.arc i t) = φ (ψ 1 (φ.symm (φ (γ.arc i (f t)))))
    rw [φ.symm_apply_apply, hf']
  · obtain ⟨f, hf, hf'⟩ := hcirc j
    refine ⟨f, hf, fun t => ?_⟩
    show φ (γ'.toFun j t) = φ (ψ 1 (φ.symm (φ (γ.toFun j (f t)))))
    rw [φ.symm_apply_apply, hf']

/-- The end of an isotopy that fixes the marked points carries a link to an equivalent one. -/
theorem equivalent_image_of_isotopy [T2Space M] (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) (hfix : ∀ t e, ψ t (P e) = P e) :
    γ.Equivalent (image γ (ψ 1) (hfix 1)) :=
  ⟨ψ, hψ, h0, hfix, fun _ => ⟨Diffeomorph.refl _ _ _, rfl, fun _ => rfl⟩,
    fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩⟩

/-- **Trefoils.**  The reflection in a plane carries the left trefoil to the right trefoil. -/
theorem image_leftTrefoil (P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    image (Clasper.Link.ofLink (P := P) Knot.leftTrefoil) Knot.mirrorMap.toDiffeomorph
      (P' := P) (fun e => e.1.elim0) = Clasper.Link.ofLink Knot.rightTrefoil :=
  Clasper.Link.ext (fun i => i.elim0) fun _ _ => rfl

/-- **Braids.**  Let `p` be a motion of `n` points in `X`.  A diffeomorphism of `X` carries the arcs
`t ↦ (p k t, t)` in `X × [0, 1]` to the arcs of the moved points. -/
theorem image_ofGraph {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [BoundarylessManifold I X] [TopologicalSpace X'] [ChartedSpace H' X']
    [IsManifold I' ∞ X'] [T2Space X'] [BoundarylessManifold I' X'] (φ : X ≃ₘ⟮I, I'⟯ X') {n : ℕ}
    (p : Fin n → Set.Icc (0 : ℝ) 1 → X) (hp : ∀ k, ContMDiff (𝓡∂ 1) I ∞ (p k))
    (hinj : ∀ k k' t, p k t = p k' t → k = k') :
    image (Clasper.Link.ofGraph p hp hinj)
      (φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞)) (fun _ => rfl) =
      Clasper.Link.ofGraph (fun k t => φ (p k t)) (fun k => φ.contMDiff.comp (hp k))
        fun k k' t h => hinj k k' t (φ.injective h) :=
  Clasper.Link.ext (fun _ _ => rfl) fun j => j.elim0

end Published2.ClasperLink.ImageSanity
