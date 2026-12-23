import Canon.Other.Proofs.Lemmas.Skein.Layers.CurveClass
import Canon.Other.Proofs.Lemmas.Skein.RoundCircles
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow

/-!
# Moving one component of a link

A component may be moved through embedded curves that avoid the other components, whatever its
framing: the class only changes by a power of `-A³`. A component moved onto a small circle that
bounds a disc in a ball free of the other components is a trivial circle.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace FramedLink

omit [FiniteDimensional ℝ E] in
/-- The link without one of its components. -/
def omitComponent (L : FramedLink I M) (i : Fin L.numComponents) : FramedLink I M where
  numComponents := Fintype.card {j : Fin L.numComponents // j ≠ i}
  band j := L.band ((Fintype.equivFin {j : Fin L.numComponents // j ≠ i}).symm j).1
  isFramedLinkBand :=
    { smooth := fun _ => L.isFramedLinkBand.smooth _
      periodic := fun _ => L.isFramedLinkBand.periodic _
      injective := fun a b u v h => by
        obtain ⟨he, hk⟩ := L.isFramedLinkBand.injective _ _ u v h
        exact ⟨(Fintype.equivFin _).symm.injective (Subtype.ext he), hk⟩
      independent := fun _ => L.isFramedLinkBand.independent _ }

omit [FiniteDimensional ℝ E] in
/-- A point lies on the link without a component exactly when it lies on another component. -/
lemma mem_image_omitComponent {L : FramedLink I M} {i : Fin L.numComponents} {x : M} :
    x ∈ (L.omitComponent i).image ↔ ∃ j, j ≠ i ∧ ∃ t, L.curve j t = x := by
  rw [mem_image]
  constructor
  · rintro ⟨j, t, rfl⟩
    exact ⟨_, ((Fintype.equivFin {j : Fin L.numComponents // j ≠ i}).symm j).2, t, rfl⟩
  · rintro ⟨j, hj, t, rfl⟩
    refine ⟨Fintype.equivFin {j : Fin L.numComponents // j ≠ i} ⟨j, hj⟩, t, ?_⟩
    simp [omitComponent, curve]

end FramedLink

namespace Skein

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

variable (o R A) in
/-- Some link whose curves are those of `L`, but `γ` at the place of the component `i`, has the
class of `L` up to a power of `-A³`. -/
def IsReachable (L : FramedLink I M) (i : Fin L.numComponents) (γ : ℝ → M) : Prop :=
  ∃ (L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ t, L'.curve (e i) t = γ t) ∧ (∀ j, j ≠ i → ∀ t, L'.curve (e j) t = L.curve j t) ∧
      IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L')

/-- A component is reached from itself. -/
lemma isReachable_self (L : FramedLink I M) (i : Fin L.numComponents) :
    IsReachable o R A L i (L.curve i) :=
  ⟨L, Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl, .of_eq rfl⟩

variable [T2Space M] {L : FramedLink I M} {i : Fin L.numComponents}

/-- A family of embedded closed curves off the other components carries one reachable curve to
another. -/
theorem IsReachable.of_family (hE : finrank ℝ E = 3) {K : ℝ × ℝ → M}
    (hK : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ K) (hper : ∀ r, Periodic (fun t => K (r, t)) 1)
    {a b : ℝ} (hvel : ∀ r ∈ uIcc a b, ∀ t, curveVelocity I (fun u => K (r, u)) t ≠ 0)
    (hinj : ∀ r ∈ uIcc a b, ∀ t u, K (r, t) = K (r, u) → ∃ k : ℤ, u = t + k)
    (hoff : ∀ r ∈ uIcc a b, ∀ j, j ≠ i → ∀ t u, K (r, t) ≠ L.curve j u) {γ γ' : ℝ → M}
    (h : IsReachable o R A L i γ) (hγ : ∀ t, K (a, t) = γ t) (hγ' : ∀ t, K (b, t) = γ' t) :
    IsReachable o R A L i γ' := by
  classical
  obtain ⟨L₁, e₁, hi₁, ho₁, hL₁⟩ := h
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun j q =>
    ⟨if j = i then K q else L.curve j q.2, 0⟩
  have hproj : ∀ j q, (Φ j q).proj = if j = i then K q else L.curve j q.2 := fun _ _ => rfl
  have hΦ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ j) := fun j => by
    refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp ?_
    by_cases hj : j = i
    · simpa [hj] using hK
    · simpa [hj] using! (L.contMDiff_curve j).comp contDiff_snd.contMDiff
  have hΦper : ∀ j r, Periodic (fun t => Φ j (r, t)) 1 := fun j r t => by
    refine congrArg (fun x : M => (⟨x, 0⟩ : TangentBundle I M)) ?_
    by_cases hj : j = i
    · simpa [hj] using hper r t
    · simpa [hj] using L.periodic_curve j t
  have hemb : ∀ r ∈ uIcc a b, ∀ j t, IsEmbeddedAt I Φ (j, r, t) := fun r hr j t => by
    refine ⟨?_, fun l u heq => ?_⟩
    · show curveVelocity I (fun u => (Φ j (r, u)).proj) t ≠ 0
      by_cases hj : j = i
      · rw [show (fun u => (Φ j (r, u)).proj) = fun u => K (r, u) from
          funext fun u => by simp [hproj, hj]]
        exact hvel r hr t
      · rw [show (fun u => (Φ j (r, u)).proj) = L.curve j from
          funext fun u => by simp [hproj, hj]]
        exact fun h => (L.isFramedLinkBand.independent j t).ne_zero 0 h
    · change (Φ j (r, t)).proj = (Φ l (r, u)).proj at heq
      simp only [hproj] at heq
      by_cases hj : j = i <;> by_cases hl : l = i
      · subst hj; subst hl
        exact ⟨rfl, hinj r hr t u (by simpa using heq)⟩
      · exact absurd (by simpa [hj, hl] using heq) (hoff r hr l hl t u)
      · exact absurd (by simpa [hj, hl] using heq.symm) (hoff r hr j hj u t)
      · exact L.isFramedLinkBand.injective j l t u
          (by simpa [hj, hl, FramedLink.curve] using heq)
  have h₁ : IsMemberAt Φ a L₁ := ⟨e₁.symm, fun l t => by
    obtain ⟨j, rfl⟩ := e₁.surjective l
    rw [Equiv.symm_apply_apply]
    simp only [hproj]
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl, hi₁, hγ]
    · rw [if_neg hj, ho₁ j hj]⟩
  obtain ⟨L₂, e₂, he₂⟩ := exists_isMemberAt hE hΦ hΦper (hemb b right_mem_uIcc)
  refine ⟨L₂, e₂.symm, fun t => ?_, fun j hj t => ?_, hL₁.trans ?_⟩
  · rw [he₂, Equiv.apply_symm_apply]; simp [hproj, hγ']
  · rw [he₂, Equiv.apply_symm_apply]; simp [hproj, hj]
  let f : FramedLink I M → Quotient (framingSetoid o R A) := fun L =>
    Quotient.mk _ (SkeinModule.mk o R A L)
  exact Quotient.exact (invariant_eq_of_forall_isEmbeddedAt (f := f)
    (fun L L' h => congrArg (Quotient.mk _) (SkeinModule.mk_eq_mk_of_isIsotopic h))
    (fun L L' e h => Quotient.sound (mk_isFramingMultiple_of_curve_eq o R hE L L' e h)) hE hΦ hΦper
    hemb h₁ ⟨e₂, he₂⟩)

/-- The horizontal circle of radius one half in space. -/
def unitCircleLink : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Closure.roundCircles (n := 1) 0 (fun _ => 0) (fun _ => 1 / 2) (fun _ => by norm_num)
    fun i j _ _ _ _ => Subsingleton.elim i j

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The points of the horizontal circle are the model of the trivial knot. -/
lemma image_unitCircleLink : unitCircleLink.image = unknotModel ∩ modelBox := by
  ext q
  rw [unitCircleLink, Closure.mem_roundCircles_image]
  constructor
  · rintro ⟨-, h1, h2⟩
    rw [sub_zero] at h1
    refine ⟨⟨by linarith, h2⟩, fun l => ?_⟩
    have h0 : |q 0| < 1 := abs_lt.2 (by constructor <;> nlinarith [mul_self_nonneg (q 1)])
    have h1' : |q 1| < 1 := abs_lt.2 (by constructor <;> nlinarith [mul_self_nonneg (q 0)])
    fin_cases l
    exacts [h0, h1', by simp [h2]]
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨0, by rw [sub_zero]; linarith, h2⟩

/-- A component moved onto the standard circle of a ball free of the others is a trivial
circle. -/
theorem IsReachable.mk_trivialCircle (hE : finrank ℝ E = 3) {γ : ℝ → M}
    (h : IsReachable o R A L i γ) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (hrange : range γ = φ '' (unknotModel ∩ modelBox))
    (hoff : ∀ j, j ≠ i → ∀ t, L.curve j t ∉ φ '' modelBox) :
    IsFramingMultiple o R A (SkeinModule.mk o R A L)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A (L.omitComponent i)) := by
  obtain ⟨L₁, e, hi, ho, hL₁⟩ := h
  have hinj := hφ.1.injective
  have himm := fun q => (hφ.bijective_mfderiv q).injective
  set U := unitCircleLink.map hφ.2.1 hinj himm
  have hd : Disjoint (L.omitComponent i).image U.image := by
    rw [FramedLink.image_map, image_unitCircleLink, Set.disjoint_left]
    rintro x hx ⟨q, hq, rfl⟩
    obtain ⟨j, hj, t, ht⟩ := FramedLink.mem_image_omitComponent.1 hx
    exact hoff j hj t ⟨q, hq.2, ht.symm⟩
  have hext : IsTrivialCircleExtension o (L.omitComponent i) ((L.omitComponent i).union U hd) := by
    refine ⟨φ, hφ, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x hx ⟨q, hq, rfl⟩
      obtain ⟨j, hj, t, ht⟩ := FramedLink.mem_image_omitComponent.1 hx
      exact hoff j hj t ⟨q, hq, ht.symm⟩
    · rw [FramedLink.support_union]
      congr 1
      rw [FramedLink.support_map,
        Closure.IsVertical.support (show Closure.IsVertical unitCircleLink from
          Closure.isVertical_roundCircles), image_unitCircleLink, image_image]
      rfl
  have himg : L₁.image = ((L.omitComponent i).union U hd).image := by
    rw [FramedLink.image_union, FramedLink.image_map, image_unitCircleLink, ← hrange]
    ext x
    rw [FramedLink.mem_image, mem_union, FramedLink.mem_image_omitComponent]
    constructor
    · rintro ⟨l, t, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective l
      by_cases hj : j = i
      · subst hj; exact .inr ⟨t, (hi t).symm⟩
      · exact .inl ⟨j, hj, t, (ho j hj t).symm⟩
    · rintro (⟨j, hj, t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨e j, t, ho j hj t⟩
      · exact ⟨e i, t, hi t⟩
  exact hL₁.trans ((mk_isFramingMultiple_of_image_eq hE himg).trans
    (.of_eq (SkeinModule.mk_trivialCircleExtension hext)))

end Skein

end Canon
