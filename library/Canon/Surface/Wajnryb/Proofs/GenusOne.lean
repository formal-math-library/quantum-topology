/-
The mapping class group of a torus by two twists.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.GroupTheory.ModularGroupPresentation
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Surface.TorusCrossOnce
import Canon.Lemmas.Surface.TorusHomeoTwist
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Surface.Wajnryb

/-!
# Wajnryb's presentation in genus one

A closed oriented surface of genus one is the torus up to an orientation-preserving
diffeomorphism, and its mapping class group by homeomorphisms is `SL(2, ℤ)` acting on the classes
of loops.  Two simple closed curves crossing once are, after a change of coordinates of
determinant one, the two circle factors, and their left-handed twists are then the matrices with
rows `(1, -1)`, `(0, 1)` and `(1, 0)`, `(1, 1)`.  These present `SL(2, ℤ)` with the braid relator
and the sixth power of their product.

## Main results

* `Surface.Wajnryb.exists_equiv_specialLinearGroup`: the matrix of a mapping class.
* `Surface.Wajnryb.isPresentation_genus_one`: the clause of Wajnryb's theorem in genus one.
-/

open Set Function Topology
open FreeGroup (of)
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Surface.Wajnryb

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- A homeomorphism that preserves a pair of orientations preserves the reversed pair. -/
private theorem preserves_neg {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) : (-o).HomeomorphPreserves (-o') h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hh x hx
  exact ⟨A, U, G, (Manifold.Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)).trans
    (congrArg Neg.neg hA), hU, hG, hv⟩

omit [T2Space S] in
/-- No homeomorphism of a nonempty surface both preserves and reverses orientation. -/
private theorem not_preserves_neg [Nonempty S] {o : Manifold.Orientation (𝓡 2) S} {r : S ≃ₜ S}
    (h : o.HomeomorphPreserves o r) : ¬ o.HomeomorphPreserves (-o) r := fun h' => by
  obtain ⟨x⟩ := ‹Nonempty S›
  have h'' := preserves_neg h'
  rw [Manifold.Orientation.neg_neg] at h''
  have h1 := ((o.homeomorphPreserves_toOther_iff o r).2 h).2 x
    BoundarylessManifold.isInteriorPoint
  have h2 := (((-o).homeomorphPreserves_toOther_iff o r).2 h'').2 x
    BoundarylessManifold.isInteriorPoint
  rw [Manifold.Orientation.toOther_neg] at h2
  exact Canon.IsTopologicallyOrientationPreservingAt.not_neg_left h1 r.continuous.continuousAt h2

/-- The reflection of the torus in the second factor, as a unit matrix. -/
private def mirror : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

/-- Conjugation by the reflection, on `SL(2, ℤ)`. -/
private def mirrorEquiv : SL(2, ℤ) ≃* SL(2, ℤ) where
  toFun A := ⟨!![A.1 0 0, -A.1 0 1; -A.1 1 0, A.1 1 1], by
    have := A.2
    rw [Matrix.det_fin_two] at this
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  invFun A := ⟨!![A.1 0 0, -A.1 0 1; -A.1 1 0, A.1 1 1], by
    have := A.2
    rw [Matrix.det_fin_two] at this
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    refine Subtype.ext ?_
    show !![(A.1 * B.1) 0 0, -(A.1 * B.1) 0 1; -(A.1 * B.1) 1 0, (A.1 * B.1) 1 1] =
      !![A.1 0 0, -A.1 0 1; -A.1 1 0, A.1 1 1] * !![B.1 0 0, -B.1 0 1; -B.1 1 0, B.1 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The homeomorphism of the reflection in coordinates. -/
private theorem coe_mirror :
    (Torus.monomialHomeo mirror : Circle × Circle → Circle × Circle) =
      Torus.linMap 1 0 0 (-1) := by
  funext x
  simp [mirror, Torus.monomialHomeo_apply, Torus.monomialMap_apply, Torus.linMap]

/-- The reflection reverses the orientation of the torus. -/
private theorem preserves_mirror :
    torusOrientation.Preserves (-torusOrientation) (Torus.monomialHomeo mirror) := by
  rw [coe_mirror]
  exact reverses_torusOrientation_linMap (by norm_num)

/-- The reflection reverses the orientation of the torus, as a homeomorphism. -/
private theorem homeomorphPreserves_mirror :
    torusOrientation.HomeomorphPreserves (-torusOrientation) (Torus.monomialHomeo mirror) :=
  Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => (Torus.contMDiff_monomialHomeo mirror).mdifferentiable (by simp) x)
    (fun x _ => preserves_mirror x)

/-- A closed oriented surface of genus one is the torus, orientation included. -/
theorem exists_diffeomorph_torus (Sg : ClosedOriented S 1) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      Sg.orientation.Preserves torusOrientation Φ := by
  have := Sg.isOfType.connectedSpace
  obtain ⟨T, Φ₀, -, hT⟩ := Sg.exists_model_other
  obtain ⟨e₁, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  obtain ⟨e₂, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType
    Canon.FlatTorus.orientedTorus
    (Canon.isSurfaceOfType_circle_prod.of_homeomorph Canon.circleProdHomeomorph.symm)
  let Φ₁ := Φ₀.trans ((e₁.trans e₂.symm).trans Canon.FlatTorus.torusDiffeomorph)
  have hcases : Sg.orientation.Preserves torusOrientation Φ₁ ∨
      Sg.orientation.Preserves (-torusOrientation) Φ₁ := by
    obtain ⟨x₀⟩ : Nonempty S := ConnectedSpace.toNonempty
    rcases Manifold.Orientation.preservesAt_or_neg Sg.orientation torusOrientation
      ((Φ₁.isLocalDiffeomorph x₀).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact .inl fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun y _ => Φ₁.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)
    · exact .inr fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun y _ => Φ₁.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)
  rcases hcases with h | h
  · exact ⟨Φ₁, h⟩
  · let R : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
      ⟨(Torus.monomialHomeo mirror).toEquiv, Torus.contMDiff_monomialHomeo _, by
        have h1 : (Torus.monomialHomeo mirror).symm = Torus.monomialHomeo mirror⁻¹ := by
          rw [map_inv]
          rfl
        show ContMDiff _ _ _ (Torus.monomialHomeo mirror).symm
        rw [h1]
        exact Torus.contMDiff_monomialHomeo _⟩
    have hR : (-torusOrientation).Preserves torusOrientation R := fun x => by
      have h1 := Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_mirror x)
      rwa [Manifold.Orientation.neg_neg] at h1
    refine ⟨Φ₁.trans R, ?_⟩
    rw [Diffeomorph.coe_trans]
    intro x
    exact Manifold.Orientation.PreservesAt.comp (f := ⇑Φ₁) (g := ⇑R) (hR (Φ₁ x)) (h x)
      (R.mdifferentiable (by simp) _) (Φ₁.mdifferentiable (by simp) _)

omit [T2Space S] in
/-- An orientation-preserving diffeomorphism onto the torus preserves orientation as a
homeomorphism. -/
private theorem homeomorphPreserves_of_preserves {o : Manifold.Orientation (𝓡 2) S}
    {Φ : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)}
    (hΦ : o.Preserves torusOrientation Φ) :
    o.HomeomorphPreserves torusOrientation Φ.toHomeomorph :=
  Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => Φ.mdifferentiable (by simp) x) fun x _ => hΦ x

/-- Transport of self-homeomorphisms through a homeomorphism. -/
private def transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (Φ : X ≃ₜ Y) :
    (X ≃ₜ X) →* (Y ≃ₜ Y) where
  toFun f := (Φ.symm.trans f).trans Φ
  map_one' := Homeomorph.ext fun y => Φ.apply_symm_apply y
  map_mul' f g := Homeomorph.ext fun y => by
    show Φ (f (g (Φ.symm y))) = Φ (f (Φ.symm (Φ (g (Φ.symm y)))))
    rw [Φ.symm_apply_apply]

private theorem transport_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : X ≃ₜ Y) (f : X ≃ₜ X) (x : X) : transport Φ f (Φ x) = Φ (f x) := by
  show Φ (f (Φ.symm (Φ x))) = _
  rw [Φ.symm_apply_apply]

omit [T2Space S] in
/-- Transport through an orientation-preserving homeomorphism carries orientation-preserving
homeomorphisms to such. -/
private theorem preserves_transport {o : Manifold.Orientation (𝓡 2) S}
    {Φ : S ≃ₜ Circle × Circle} (hΦ : o.HomeomorphPreserves torusOrientation Φ)
    {f : S ≃ₜ S} (hf : o.HomeomorphPreserves o f) :
    torusOrientation.HomeomorphPreserves torusOrientation (transport Φ f) := by
  have h := ((hΦ.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
    |>.trans_of_isInteriorPoint hf fun _ _ => BoundarylessManifold.isInteriorPoint)
    |>.trans_of_isInteriorPoint hΦ fun _ _ => BoundarylessManifold.isInteriorPoint
  exact h

omit [T2Space S] in
/-- Transport back through an orientation-preserving homeomorphism. -/
private theorem preserves_transport_symm {o : Manifold.Orientation (𝓡 2) S}
    {Φ : S ≃ₜ Circle × Circle} (hΦ : o.HomeomorphPreserves torusOrientation Φ)
    {u : Circle × Circle ≃ₜ Circle × Circle}
    (hu : torusOrientation.HomeomorphPreserves torusOrientation u) :
    o.HomeomorphPreserves o (transport Φ.symm u) := by
  have h := (hΦ.trans_of_isInteriorPoint hu fun _ _ => BoundarylessManifold.isInteriorPoint)
    |>.trans_of_isInteriorPoint
      (hΦ.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  exact h

omit [T2Space S] in
/-- Transport back of a reversing homeomorphism reverses. -/
private theorem reverses_transport_symm {o : Manifold.Orientation (𝓡 2) S}
    {Φ : S ≃ₜ Circle × Circle} (hΦ : o.HomeomorphPreserves torusOrientation Φ)
    {u : Circle × Circle ≃ₜ Circle × Circle}
    (hu : torusOrientation.HomeomorphPreserves (-torusOrientation) u) :
    o.HomeomorphPreserves (-o) (transport Φ.symm u) := by
  have h := (hΦ.trans_of_isInteriorPoint hu fun _ _ => BoundarylessManifold.isInteriorPoint)
    |>.trans_of_isInteriorPoint
      ((preserves_neg hΦ).symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  exact h

/-- A homeomorphism of a surface of genus one homotopic to the identity is isotopic to it. -/
theorem isotopicThrough_one_of_homotopic (Sg : ClosedOriented S 1) {f : S ≃ₜ S}
    (h : (f : C(S, S)).Homotopic (ContinuousMap.id S)) :
    Homeomorph.IsotopicThrough (homeoGroup Sg.orientation (∅ : Set S)) f 1 := by
  have := Sg.isOfType.connectedSpace
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨q, hq⟩ := Canon.exists_mulEquiv_of_homotopic h (x := x) rfl rfl
  refine isotopicThrough_homeoGroup_of_top
    (Sg.isOfType.isotopicThrough_one_of_conj le_rfl f q 1 fun a => ?_)
  have hm : ∀ F : C(S, S), FundamentalGroup.mapOfEq F (rfl : F x = F x) a =
      FundamentalGroup.map F x a := fun F =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have h' := hq a
  rw [hm, hm] at h'
  simp only [map_one, MulAut.one_apply]
  exact h'.trans (Canon.fundamentalGroup_map_id a)

/-- In coordinates given by an orientation-preserving homeomorphism onto the torus, the mapping
class group of a surface of genus one is `SL(2, ℤ)`, by the action on classes of loops. -/
theorem exists_equiv_specialLinearGroup (Sg : ClosedOriented S 1) (Φ : S ≃ₜ Circle × Circle)
    (hΦ : Sg.orientation.HomeomorphPreserves torusOrientation Φ) :
    ∃ Λ : HomeoMod Sg.orientation (∅ : Set S) ≃* SL(2, ℤ),
      ∀ (f : homeoGroup Sg.orientation (∅ : Set S)),
        (((transport Φ f : Circle × Circle ≃ₜ Circle × Circle)) :
          C(Circle × Circle, Circle × Circle)).Homotopic
            (Torus.monomialMap (Λ (QuotientGroup.mk f)).1) := by
  have := Sg.isOfType.connectedSpace
  let G := homeoGroup Sg.orientation (∅ : Set S)
  let cj : (S ≃ₜ S) → C(Circle × Circle, Circle × Circle) := fun f =>
    ((transport Φ f : Circle × Circle ≃ₜ Circle × Circle) : _)
  have hcj : ∀ f g, cj (f * g) = (cj f).comp (cj g) := fun f g => by
    simp only [cj, map_mul]
    rfl
  have hcj1 : cj 1 = ContinuousMap.id _ := by
    simp only [cj, map_one]
    rfl
  have hback : ∀ f : S ≃ₜ S, (cj f).Homotopic (ContinuousMap.id _) →
      (f : C(S, S)).Homotopic (ContinuousMap.id S) := fun f hf => by
    have := ((ContinuousMap.Homotopic.refl (Φ.symm : C(Circle × Circle, S))).comp hf).comp
      (ContinuousMap.Homotopic.refl (Φ : C(S, Circle × Circle)))
    convert this using 1 <;> ext1 x <;> simp [cj, transport]
  have hex : ∀ f : S ≃ₜ S, ∃ A, (cj f).Homotopic (Torus.monomialMap A) := fun f =>
    (Torus.exists_homotopic_monomialMap (cj f)).imp fun A h => h.1
  choose χ₀ hχ₀ using hex
  let χ : (S ≃ₜ S) →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := χ₀
      map_one' := Torus.monomialMap_homotopic_iff.1 <| (hχ₀ 1).symm.trans <| by
        rw [hcj1, Torus.monomialMap_one]
      map_mul' := fun f g => Torus.monomialMap_homotopic_iff.1 <| (hχ₀ (f * g)).symm.trans <| by
        rw [hcj, Torus.monomialMap_mul]
        exact (hχ₀ f).comp (hχ₀ g) }
  -- the maps of matrices
  let w : (Matrix (Fin 2) (Fin 2) ℤ)ˣ → S ≃ₜ S := fun u =>
    transport Φ.symm (Torus.monomialHomeo u)
  have hw : ∀ u, χ (w u) = (u : Matrix (Fin 2) (Fin 2) ℤ) := fun u => by
    refine Torus.monomialMap_homotopic_iff.1 ((hχ₀ (w u)).symm.trans ?_)
    rw [← Torus.coe_monomialHomeo]
    convert ContinuousMap.Homotopic.refl _ using 1
    ext1 x
    simp [cj, w, transport]
  have hwG : ∀ u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, (u : Matrix (Fin 2) (Fin 2) ℤ).det = 1 →
      w u ∈ G := fun u hu => by
    have h1 : torusOrientation.HomeomorphPreserves torusOrientation (Torus.monomialHomeo u) :=
      Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (fun x _ => (Torus.contMDiff_monomialHomeo u).mdifferentiable (by simp) x)
        (fun x _ => (Torus.monomialHomeo_mem_diffeoGroup torusOrientation u hu).1.1.2.2 x)
    exact mem_homeoGroup_empty (preserves_transport_symm hΦ h1)
  have hdet : ∀ f ∈ G, (χ f).det = 1 := by
    intro f hf
    have hu : IsUnit (χ f).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (χ.toHomUnits f).isUnit
    refine (Int.isUnit_iff.1 hu).resolve_right fun hneg => ?_
    have hJ : (mirror : Matrix (Fin 2) (Fin 2) ℤ) * mirror = 1 := by decide
    have hmem := hwG (χ.toHomUnits f * mirror) (by
      rw [Units.val_mul, Matrix.det_mul, MonoidHom.coe_toHomUnits, hneg]
      decide)
    let g := f⁻¹ * w (χ.toHomUnits f * mirror)
    have hg : χ g = (mirror : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [map_mul, hw, Units.val_mul, MonoidHom.coe_toHomUnits, ← mul_assoc, ← map_mul,
        inv_mul_cancel, map_one, one_mul]
    have hid : (cj (g * w mirror)).Homotopic (ContinuousMap.id _) := by
      have := hχ₀ (g * w mirror)
      rwa [show χ₀ (g * w mirror) = χ g * χ (w mirror) from χ.map_mul g (w mirror), hg, hw, hJ,
        Torus.monomialMap_one] at this
    have hgr : g * w mirror ∈ G :=
      (isotopicThrough_one_of_homotopic Sg (hback _ hid)).mem_left
    have hr : w mirror ∈ G := (Subgroup.mul_mem_cancel_left _ (mul_mem (inv_mem hf) hmem)).1 hgr
    exact not_preserves_neg hr.1 (reverses_transport_symm hΦ homeomorphPreserves_mirror)
  let χG : G →* SL(2, ℤ) :=
    { toFun := fun f => ⟨χ f, hdet f f.2⟩
      map_one' := Subtype.ext (map_one χ)
      map_mul' := fun f g => Subtype.ext (map_mul χ (f : S ≃ₜ S) g) }
  have hker : χG.ker = Homeomorph.isotopicToOne G := by
    ext f
    constructor
    · intro h
      have h' : χ (f : S ≃ₜ S) = 1 := congrArg Subtype.val (show χG f = 1 from h)
      refine Homeomorph.mem_isotopicToOne.2 (isotopicThrough_one_of_homotopic Sg (hback _ ?_))
      have := hχ₀ (f : S ≃ₜ S)
      rwa [show χ₀ (f : S ≃ₜ S) = 1 from h', Torus.monomialMap_one] at this
    · intro h
      obtain ⟨F⟩ := Homeomorph.mem_isotopicToOne.1 h
      refine MonoidHom.mem_ker.2 (Subtype.ext (Torus.monomialMap_homotopic_iff.1
        ((hχ₀ (f : S ≃ₜ S)).symm.trans ?_)))
      show (cj f).Homotopic (Torus.monomialMap (1 : Matrix (Fin 2) (Fin 2) ℤ))
      rw [Torus.monomialMap_one]
      have := ((ContinuousMap.Homotopic.refl (Φ : C(S, Circle × Circle))).comp
        ⟨F.toHomotopy⟩).comp (ContinuousMap.Homotopic.refl (Φ.symm : C(Circle × Circle, S)))
      convert this using 1 <;> ext1 x <;> simp [cj, transport]
  have hsurj : Surjective χG := fun A =>
    ⟨⟨w (Matrix.SpecialLinearGroup.toGL A), hwG _ A.2⟩, Subtype.ext (hw _)⟩
  refine ⟨MulEquiv.ofBijective (QuotientGroup.lift (Homeomorph.isotopicToOne G) χG hker.ge)
    ⟨?_, ?_⟩, fun f => hχ₀ f⟩
  · refine (injective_iff_map_eq_one _).2 fun φ => QuotientGroup.induction_on φ fun f hf => ?_
    exact (QuotientGroup.eq_one_iff f).2 (hker.le (MonoidHom.mem_ker.2 hf))
  · exact QuotientGroup.lift_surjective_of_surjective _ χG hsurj hker.ge

omit [T2Space S] in
/-- An essential simple closed curve is carried onto `Circle × {1}`, with its parameter, by an
orientation-preserving homeomorphism. -/
theorem exists_mem_homeoGroup_straighten (Sg : ClosedOriented S 1) (Φ : S ≃ₜ Circle × Circle)
    (hΦ : Sg.orientation.HomeomorphPreserves torusOrientation Φ) {γ : C(Circle, Circle × Circle)}
    (hγ : Injective γ) (hess : ¬ γ.Nullhomotopic) :
    ∃ k : homeoGroup Sg.orientation (∅ : Set S),
      ∀ ζ, transport Φ k (γ ζ) = (ζ, 1) := by
  have := Sg.isOfType.connectedSpace
  obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_torus_meridian γ.continuous hγ hess
  let k := transport Φ.symm H.symm
  have hk : ∀ ζ, transport Φ k (γ ζ) = (ζ, 1) := fun ζ => by
    simp [k, transport, ← hH]
  rcases Sg.orientation.homeomorphPreserves_or_neg Sg.orientation k with h | h
  · exact ⟨⟨k, mem_homeoGroup_empty h⟩, hk⟩
  have hr := preserves_neg (reverses_transport_symm hΦ homeomorphPreserves_mirror)
  rw [Manifold.Orientation.neg_neg] at hr
  refine ⟨⟨transport Φ.symm (Torus.monomialHomeo mirror) * k, mem_homeoGroup_empty ?_⟩,
    fun ζ => ?_⟩
  · exact h.trans_of_isInteriorPoint hr fun _ _ => BoundarylessManifold.isInteriorPoint
  · rw [map_mul, Homeomorph.mul_apply, hk]
    simp [transport, mirror, Torus.monomialHomeo_apply, Torus.monomialMap_apply]

omit [T2Space S] in
/-- Two diffeomorphisms of one mapping class have one class by homeomorphisms. -/
theorem mk_inclusion_eq {o : Manifold.Orientation (𝓡 2) S} {f f' : diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : Mod o (∅ : Set S)) = QuotientGroup.mk f') :
    (QuotientGroup.mk (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) ∅) f) :
        HomeoMod o (∅ : Set S)) =
      QuotientGroup.mk (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) ∅) f') := by
  refine HomeoMod.mk_eq_mk_iff.2 ?_
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 h))
  exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
    ⟨diffeoGroup_le_homeoGroup ∅ hk.1, hk.2⟩⟩

/-- In coordinates in which a curve is `Circle × {1}` its left-handed twist has rows `(1, -1)`
and `(0, 1)`. -/
theorem matrix_isLeftDehnTwist (Sg : ClosedOriented S 1)
    (Φ : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
    (hΦ : Sg.orientation.Preserves torusOrientation Φ)
    {Λ : HomeoMod Sg.orientation (∅ : Set S) ≃* SL(2, ℤ)}
    (hΛ : ∀ f : homeoGroup Sg.orientation (∅ : Set S),
      (((transport Φ.toHomeomorph f : Circle × Circle ≃ₜ Circle × Circle)) :
        C(Circle × Circle, Circle × Circle)).Homotopic
          (Torus.monomialMap (Λ (QuotientGroup.mk f)).1))
    {c : Set S} {T : HomeoMod Sg.orientation (∅ : Set S)}
    (hT : IsLeftDehnTwist Sg.orientation c T) (k : homeoGroup Sg.orientation (∅ : Set S))
    (hk : Φ '' ((k : S ≃ₜ S) '' c) = range Torus.loopFst) :
    Λ (QuotientGroup.mk k) * Λ T * (Λ (QuotientGroup.mk k))⁻¹ = Torus.twistMatrix⁻¹ := by
  obtain ⟨h, f, f', c₀, he, ⟨e, f₁, hemb, hsm, hor, -, hcore, hfe, hfo, hcl⟩, hc, rfl⟩ := hT
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := Sg.orientation) ∅)
  have hf : f = i f' := Subtype.ext he.symm
  have hf₁ : (QuotientGroup.mk (i f₁) : HomeoMod Sg.orientation (∅ : Set S)) =
      (QuotientGroup.mk f)⁻¹ := by
    rw [hf, ← QuotientGroup.mk_inv, ← map_inv]
    exact mk_inclusion_eq hcl
  suffices key : (Λ (QuotientGroup.mk ((k * h) * i f₁ * (k * h)⁻¹))).1 = Torus.twistMatrix.1 by
    have h1 : Λ (QuotientGroup.mk ((k * h) * i f₁ * (k * h)⁻¹)) = Torus.twistMatrix :=
      Subtype.ext key
    rw [← h1, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
    congr 1
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf₁]
    group
  set g : homeoGroup Sg.orientation (∅ : Set S) := (k * h) * i f₁ * (k * h)⁻¹ with hg
  let H : Circle × Circle ≃ₜ Circle × Circle := transport Φ.toHomeomorph (k * h : S ≃ₜ S)
  have hH : torusOrientation.HomeomorphPreserves torusOrientation H :=
    preserves_transport (homeomorphPreserves_of_preserves hΦ) (k * h).2.1
  have hor' : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves torusOrientation
      (Φ ∘ e) := fun p =>
    Manifold.Orientation.PreservesAt.comp (hΦ _) (hor p) (Φ.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) p)
  have hHe : ∀ p, H (Φ (e p)) = Φ ((k * h : S ≃ₜ S) (e p)) := fun p =>
    transport_apply _ _ _
  have hHc : H '' ((Φ ∘ e) '' {p | (p.2 : ℝ) = 1 / 2}) = range Torus.loopFst := by
    rw [← hk, ← hc, ← hcore, image_image, image_image, image_image, image_image]
    exact image_congr fun p _ => hHe p
  have key := Torus.loopClass_comp_of_homeomorph_twist (g :=
      ((transport Φ.toHomeomorph (g : S ≃ₜ S) : Circle × Circle ≃ₜ Circle × Circle) :
        C(Circle × Circle, Circle × Circle))) (n := 1) hH (Φ.contMDiff.comp hsm)
    (Φ.injective.comp hemb.injective) hor' hHc (fun p => ?_) (fun x hx => ?_)
  · have hact := fun γ => (Torus.loopClass_comp_of_homotopic (hΛ g) γ).symm.trans (key γ)
    have h1 := hact Torus.loopFst
    have h2 := hact Torus.loopSnd
    rw [Torus.loopClass_loopFst] at h1
    rw [Torus.loopClass_loopSnd] at h2
    have h100 := congrFun h1 0
    have h110 := congrFun h1 1
    have h201 := congrFun h2 0
    have h211 := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h100 h110 h201 h211
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Torus.twistMatrix, h100, h110, h201, h211]
  · show transport Φ.toHomeomorph (g : S ≃ₜ S) (H (Φ (e p))) = H (Φ (e _))
    rw [hHe, hHe]
    refine (transport_apply _ _ _).trans (congrArg Φ ?_)
    simp [hg, i, hfe]
  · show transport Φ.toHomeomorph (g : S ≃ₜ S) x = x
    obtain ⟨y, rfl⟩ := Φ.surjective x
    refine (transport_apply _ _ _).trans (congrArg Φ ?_)
    have hy : (k * h : S ≃ₜ S).symm y ∉ range e := fun ⟨p, hp⟩ => hx ⟨p, by
      show H (Φ (e p)) = Φ y
      rw [hHe, hp, Homeomorph.apply_symm_apply]⟩
    show (k * h : S ≃ₜ S) ((f₁ : S ≃ₜ S) ((k * h : S ≃ₜ S).symm y)) = y
    rw [hfo _ hy, Homeomorph.apply_symm_apply]

/-- The left-handed twist matrix. -/
private theorem twistMatrix_inv_val : (Torus.twistMatrix⁻¹).1 = !![1, -1; 0, 1] := by decide

/-- The image of a vector by which a matrix is conjugated to `Torus.twistMatrix⁻¹`. -/
private theorem eq_shear_of_mulVec {D A : SL(2, ℤ)} {q : ℤ} (hq : q = 1 ∨ q = -1)
    (hv : D.1.mulVec ![0, q] = ![1, 0]) (hA : D * A * D⁻¹ = Torus.twistMatrix⁻¹) :
    A.1 = !![1, 0; 1, 1] := by
  have h01 : D.1 0 1 * q = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
  have h11 : D.1 1 1 = 0 := by
    have := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact this.resolve_right (by omega)
  have hdet := D.2
  rw [Matrix.det_fin_two, h11, mul_zero, zero_sub] at hdet
  have hAe : A = D⁻¹ * Torus.twistMatrix⁻¹ * D := by rw [← hA]; group
  rw [hAe, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    twistMatrix_inv_val, Matrix.SpecialLinearGroup.coe_inv]
  rcases hq with rfl | rfl
  · have h01' : D.1 0 1 = 1 := by linarith
    have h10 : D.1 1 0 = -1 := by rw [h01'] at hdet; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h01', h10, h11]
  · have h01' : D.1 0 1 = -1 := by linarith
    have h10 : D.1 1 0 = 1 := by rw [h01'] at hdet; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h01', h10, h11]

/-- In genus one the left-handed twists about two curves which cross once present the mapping
class group with the braid relator and the sixth power of their product. -/
theorem isPresentation_genus_one (Sg : ClosedOriented S 1) (c : Fin 2 → Set S)
    (T : Fin 2 → HomeoMod Sg.orientation (∅ : Set S)) (hc : IsCurveChain c)
    (hT : ∀ i, IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    (FreeGroup.lift T).IsPresentation
      {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹, (of 0 * of 1) ^ 6} := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_torus Sg
  have hΦ' := homeomorphPreserves_of_preserves hΦ
  obtain ⟨Λ, hΛ⟩ := exists_equiv_specialLinearGroup Sg Φ.toHomeomorph hΦ'
  choose σ hσ hσr using hc.isSimpleClosedCurve
  let γ : Fin 2 → C(Circle, Circle × Circle) := fun i =>
    ⟨fun z => Φ (σ i z), Φ.continuous.comp (hσ i).continuous⟩
  have hγi : ∀ i, Injective (γ i) := fun i => Φ.injective.comp (hσ i).injective
  have hγr : ∀ i, range (γ i) = Φ '' c i := fun i => by
    rw [← hσr i, ← range_comp]
    rfl
  have hcr : CrossOnce (range (γ 0)) (range (γ 1)) := by
    rw [hγr, hγr]
    exact (crossOnce_image_homeomorph Φ.toHomeomorph).2 (hc.crossOnce 0 1 rfl)
  have hess : ∀ i, ¬ (γ i).Nullhomotopic := by
    intro i
    fin_cases i
    · exact Torus.not_nullhomotopic_of_crossOnce (hγi 0) (hγi 1) hcr
    · exact Torus.not_nullhomotopic_of_crossOnce (hγi 1) (hγi 0) hcr.symm
  choose k hk using fun i =>
    exists_mem_homeoGroup_straighten Sg Φ.toHomeomorph hΦ' (hγi i) (hess i)
  let B : Fin 2 → SL(2, ℤ) := fun i => Λ (QuotientGroup.mk (k i))
  have hvec : ∀ (i j : Fin 2), (B i).1.mulVec (Torus.loopClass (γ j)) =
      Torus.loopClass (((transport Φ.toHomeomorph (k i) : Circle × Circle ≃ₜ Circle × Circle) :
        C(Circle × Circle, Circle × Circle)).comp (γ j)) := fun i j =>
    (Torus.loopClass_comp_of_homotopic (hΛ (k i)) (γ j)).symm
  have hfst : ∀ i, ((transport Φ.toHomeomorph (k i) : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).comp (γ i) = Torus.loopFst := fun i =>
    ContinuousMap.ext fun z => hk i z
  have htw : ∀ i, B i * Λ (T i) * (B i)⁻¹ = Torus.twistMatrix⁻¹ := fun i => by
    refine matrix_isLeftDehnTwist Sg Φ hΦ hΛ (hT i) (k i) ?_
    rw [← hfst i, ← hσr i, ← range_comp, ← range_comp]
    exact congrArg range (funext fun z => (transport_apply Φ.toHomeomorph _ (σ i z)).symm)
  -- the coordinates of the second curve
  let δ := ((transport Φ.toHomeomorph (k 0) : Circle × Circle ≃ₜ Circle × Circle) :
    C(Circle × Circle, Circle × Circle)).comp (γ 1)
  obtain ⟨p, q, hδ, hq⟩ : ∃ p q, Torus.loopClass δ = ![p, q] ∧ (q = 1 ∨ q = -1) := by
    refine ⟨_, _, funext fun i => by fin_cases i <;> rfl,
      Torus.loopClass_one_eq_one_or_neg_one_of_crossOnce
        ((transport Φ.toHomeomorph (k 0 : S ≃ₜ S)).injective.comp (hγi 1)) ?_⟩
    rw [← hfst 0]
    show CrossOnce (range (⇑(transport Φ.toHomeomorph (k 0 : S ≃ₜ S)) ∘ γ 0))
      (range (⇑(transport Φ.toHomeomorph (k 0 : S ≃ₜ S)) ∘ γ 1))
    rw [range_comp, range_comp]
    exact (crossOnce_image_homeomorph _).2 hcr
  let C : SL(2, ℤ) := ⟨!![1, -(p * q); 0, 1], by simp [Matrix.det_fin_two_of]⟩
  let M := C * B 0
  let D := B 1 * M⁻¹
  have hD : D.1.mulVec ![0, q] = ![1, 0] := by
    have hM : M.1.mulVec (Torus.loopClass (γ 1)) = ![0, q] := by
      show (C.1 * (B 0).1).mulVec _ = _
      rw [← Matrix.mulVec_mulVec, hvec 0 1]
      show C.1.mulVec (Torus.loopClass δ) = _
      rw [hδ]
      ext a
      fin_cases a <;> simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases hq with h | h <;> rw [h] <;> ring
    have hinv : D.1 * M.1 = (B 1).1 := congrArg Subtype.val (inv_mul_cancel_right (B 1) M)
    rw [← hM, Matrix.mulVec_mulVec, hinv, hvec 1 1, hfst 1, Torus.loopClass_loopFst]
  have h0 : M * Λ (T 0) * M⁻¹ = Torus.twistMatrix⁻¹ := by
    rw [show M * Λ (T 0) * M⁻¹ = C * (B 0 * Λ (T 0) * (B 0)⁻¹) * C⁻¹ by
      simp only [M]; group, htw 0]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      twistMatrix_inv_val, Matrix.SpecialLinearGroup.coe_inv]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [C, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (M * Λ (T 1) * M⁻¹).1 = !![1, 0; 1, 1] := by
    refine eq_shear_of_mulVec hq hD ?_
    rw [← htw 1]
    simp only [D]
    group
  let Θ : HomeoMod Sg.orientation (∅ : Set S) ≃* SL(2, ℤ) :=
    (Λ.trans (MulAut.conj M)).trans mirrorEquiv
  have hΘ0 : ((Θ.toMonoidHom.comp (FreeGroup.lift T)) (of 0) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    show (mirrorEquiv (MulAut.conj M (Λ (FreeGroup.lift T (of 0))))).1 = _
    rw [FreeGroup.lift_apply_of, MulAut.conj_apply, h0]
    show !![(Torus.twistMatrix⁻¹).1 0 0, -(Torus.twistMatrix⁻¹).1 0 1;
      -(Torus.twistMatrix⁻¹).1 1 0, (Torus.twistMatrix⁻¹).1 1 1] = _
    rw [twistMatrix_inv_val]
    simp
  have hΘ1 : ((Θ.toMonoidHom.comp (FreeGroup.lift T)) (of 1) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
    show (mirrorEquiv (MulAut.conj M (Λ (FreeGroup.lift T (of 1))))).1 = _
    rw [FreeGroup.lift_apply_of, MulAut.conj_apply]
    show !![(M * Λ (T 1) * M⁻¹).1 0 0, -(M * Λ (T 1) * M⁻¹).1 0 1;
      -(M * Λ (T 1) * M⁻¹).1 1 0, (M * Λ (T 1) * M⁻¹).1 1 1] = _
    rw [h1]
    simp
  constructor
  · intro y
    obtain ⟨x, hx⟩ := Matrix.SpecialLinearGroup.surjective_of_transvections hΘ0 hΘ1 (Θ y)
    exact ⟨x, Θ.injective hx⟩
  · rw [show (FreeGroup.lift T).ker = (Θ.toMonoidHom.comp (FreeGroup.lift T)).ker from
      (MonoidHom.ker_comp_of_injective _ _ Θ.injective).symm]
    exact Matrix.SpecialLinearGroup.ker_eq_normalClosure_of_transvections hΘ0 hΘ1

end Surface.Wajnryb

end
