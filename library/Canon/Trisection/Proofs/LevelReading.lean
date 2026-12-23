/-
A configuration read as data in handle form beside the circles of the dots.
-/
import Canon.Trisection.Proofs.Evaluation.DotsMatrix
import Canon.Trisection.Proofs.Flat.Dots
import Canon.Trisection.Proofs.Flat.LooseValue
import Canon.Trisection.Proofs.Flat.MixedIsotopy
import Canon.Trisection.Proofs.Flat.Shift
import Canon.Trisection.Proofs.Loose.Redundant
import Canon.Trisection.Proofs.Standard.CollarFraming
import Canon.Trisection.Proofs.Standard.Position
import Canon.Trisection.Proofs.Standard.WordModel

/-!
# A configuration read as data in handle form

The curves of the third colour of a configuration, standing on the surface of a braid word and
seen from above, make a plumbed link; with the meridians of the first `k₀` handles pushed off the
surface, which become the circles of the dots, they present the manifold.  The data read from them
have as value the contraction of a code of the diagram times a power of the pairing.

## Main results

* `HandleCalculus.IsLevelConfiguration.exists_levelReading`.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Canon.SurgeryDiagram Standard Flat
open Canon.RegularFunction (incl)

universe w v u

/-- The handles of the standard surface of genus `q + p`: the dotted ones are the first `q`. -/
def levelHandle {G : ℕ} (p q : ℕ) (h : q + p = G) : Fin (p + q) ≃ Fin G :=
  finAddFlip.trans (finCongr h)

/-- The dual handles follow the dotted ones. -/
theorem levelHandle_dual {G p q : ℕ} (h : q + p = G) (i : Fin p) :
    (levelHandle p q h (dualHandle i) : ℕ) = q + i := by
  simp [levelHandle, dualHandle]

/-- The dotted handles come first. -/
theorem levelHandle_dotted {G p q : ℕ} (h : q + p = G) (i : Fin q) :
    (levelHandle p q h (dottedHandle i) : ℕ) = i := by
  simp [levelHandle, dottedHandle]

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  {A B B' : Type*} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring B'] [HopfAlgebra k B'] [FiniteDimensional k B']
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] B' →ₗ[k] k} {R : B' →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : B'}

variable (C) in
/-- **A configuration read as data in handle form.** -/
theorem IsLevelConfiguration.exists_levelReading [ConnectedSpace Y.carrier]
    (h : IsLevelConfiguration T Y c H) (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hA : colourFactor (k := k) ΛA ΛB ΛC 0 ≠ 0) (hB : colourFactor (k := k) ΛA ΛB ΛC 1 ≠ 0)
    {D : Trisection.Code T.genus} (hD : Trisection.IsCode T D) :
    ∃ p, T.genus ≤ T.k 0 + p ∧ ∃ (P₀ : PlumbingCharts (p + T.k 0)) (M : Canon.Link)
      (F : HandleForm p (T.k 0) M.numComponents) (place : F.Meet → Fin M.numComponents × ℝ)
      (hR : IsPlumbedReading P₀ M F place) (F' L : SpatialFramedLink)
      (e : Fin T.genus ≃ Fin L.numComponents) (hKF : L.IsApart F')
      (eK : Fin L.numComponents ≃ Fin M.numComponents) (eF : Fin F'.numComponents ≃ Fin (T.k 0)),
      (L.join F' hKF).IsIsotopicVia
          (hR.isPlumbed.dottedFramedLink dottedHandle (Fin.natAdd_injective (T.k 0) p))
          (finSumFinEquiv.symm.trans ((eK.sumCongr eF).trans finSumFinEquiv)) ∧
        (∃ E, IsPairPresentation Y E F' L e) ∧
        (∀ W : Fin T.genus → SimpleClass C → k, HasPairValue Y (kappaBand c) W
          (pairValue k F' L fun i => W (e.symm i))) ∧
        F.code.value P Q R ΛA ΛB ΛC =
          P ΛA ΛB ^ (T.k 0 + p - T.genus) * D.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨G, hgG, hkG, hstd⟩ := h.exists_standardPosition C hb hA hB
  obtain ⟨w, rfl⟩ := exists_word_length G
  obtain ⟨κ, b, hb', hκ, hcore, hlink, hvalue⟩ := hstd (HandleModel.ofWord w)
  obtain ⟨p, hp⟩ : ∃ p, T.k 0 + p = (codeWord w).length := ⟨_, Nat.add_sub_cancel' hkG⟩
  set σ := levelHandle p (T.k 0) hp with hσe
  let κ' : Fin T.genus → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet := κ
  obtain ⟨ψ, hψ, hvis, htr⟩ := exists_visible_isTransverse w (HandleModel.ofWord w).orientation
    (Sum.elim (fun i => (handledSphere w).meridian (σ i))
      fun i => (handledSphere w).rim (σ i)) κ' hκ
  let γ : Fin T.genus → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
    fun j => (κ' j).mapDiffeomorph ψ
  have hrange : ∀ j, (γ j).range = ψ '' (κ' j).range := fun j =>
    SimpleClosedCurve.range_mapDiffeomorph _ _
  have hA' : ∀ i j, ((handledSphere w).meridian (σ i)).IsTransverse (γ j) :=
    fun i j => htr (.inl i) j
  have hB' : ∀ i j, ((handledSphere w).rim (σ i)).IsTransverse (γ j) :=
    fun i j => htr (.inr i) j
  have hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range := fun i j hij => by
    show Disjoint (γ i).range (γ j).range
    rw [hrange, hrange]
    exact (Set.disjoint_image_iff ψ.injective).2 (hκ hij)
  obtain ⟨F, place, hR⟩ :=
    exists_isPlumbedReading γ hγ (HandleModel.ofWord w).orientation σ.bijective hvis hA' hB'
  obtain ⟨δ, η, shift, hS⟩ := exists_isShift hR hvis
  obtain ⟨f₁, hf₁, hdot, hdual⟩ := exists_isotopy_secondCurve (w := w) σ.injective hS.abs_le
    (HandleModel.ofWord w).orientation
  obtain ⟨L, eL, hL⟩ := exists_surfaceFramedLink (HandleModel.ofWord w) γ hγ
  obtain ⟨hP, hW⟩ := hlink ψ hψ L eL hL
  have hcurve : ∀ j t, L.curve (eL j) t = incl (γ j t) := fun j t =>
    (congrArg Bundle.TotalSpace.proj (hL j t)).trans
      (squeezedCollar_zero (HandleModel.ofWord w) (γ j t))
  have hKF : L.IsApart (surfaceLink (HandleModel.ofWord w).collar.layerCollar b hb') :=
    isApart_surfaceLink _ hb' fun i t => by
      obtain ⟨j, rfl⟩ := eL.surjective i
      rw [hcurve]
      exact RegularFunction.toFun_incl (f := surfaceFunction w) _
  choose hi t₀ ht₀ using hcore
  have hiso : (L.join _ hKF).IsIsotopicVia
      (hR.isPlumbed.dottedFramedLink dottedHandle (Fin.natAdd_injective (T.k 0) p))
      (finSumFinEquiv.symm.trans ((eL.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv)) :=
    isIsotopicVia_dottedFramedLink σ.injective _ hb'
      (fun i => ⟨fun t => t + (t₀ i + 1 / 2), contDiff_id.add contDiff_const,
        fun t => by simp, fun t => by ring⟩)
      (fun i t => by
        rw [show σ (dottedHandle i) = (⟨i, hi i⟩ : Fin _) from
          Fin.ext (levelHandle_dotted hp i)]
        refine (ht₀ i t).trans (congrArg ((handledSphere w).meridian _) ?_)
        show -(t + t₀ i) = 1 / 2 - (t + (t₀ i + 1 / 2))
        ring)
      hR.isPlumbed (fun j t => hvis j ⟨t, rfl⟩) eL hcurve (fun j t => by
        have hh : HEq (L.framing (eL j) t) (surfaceBand (squeezedCollar (HandleModel.ofWord w))
            (γ j) t).2 := (Bundle.TotalSpace.ext_iff.1 (hL j t)).2
        exact (congrArg (fderiv ℝ (surfaceFun w) (incl (γ j t))) (eq_of_heq hh)).trans_lt
          (fderiv_surfaceBand_squeezedCollar_neg (HandleModel.ofWord w) (γ j) t))
      hKF (Fin.natAdd_injective (T.k 0) p)
  -- the system of the surface is the three colours of the stage
  let E : (Fin (p + T.k 0) ⊕ Fin (p + T.k 0)) ⊕ Fin T.genus ≃
      Fin (codeWord w).length ⊕ Fin (codeWord w).length ⊕ Fin T.genus :=
    (Equiv.sumAssoc _ _ _).trans (σ.sumCongr (σ.sumCongr (Equiv.refl _)))
  have hcol : ∀ i, stageCol (codeWord w).length T.genus (E i) =
      systemColour p (T.k 0) T.genus i := by
    rintro ((i | i) | j) <;> rfl
  let γ' := fun a => systemCurve w σ hS.abs_le γ (E.symm a)
  have hl : IsLooseSystem (stageCol (codeWord w).length T.genus) γ' :=
    (isLooseSystem_systemCurve (hσ := σ.injective) hvis hS hA' hB' hγ).comp E.symm.injective
      (fun a => by rw [← hcol, E.apply_symm_apply]) fun _ => rfl
  have hγ' : ∀ i, γ' (E i) = systemCurve w σ hS.abs_le γ i := fun i =>
    congrArg (systemCurve w σ hS.abs_le γ) (E.symm_apply_apply i)
  have hcode := hvalue D hD id f₁ ψ
    (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId hf₁ hψ γ' hl
    (fun a => by
      obtain ⟨i, rfl⟩ := σ.surjective a
      exact (congrArg SimpleClosedCurve.range (hγ' (.inl (.inl i)))).trans (image_id _).symm)
    (fun a => by
      obtain ⟨i, rfl⟩ := σ.surjective a
      refine (congrArg SimpleClosedCurve.range (hγ' (.inl (.inr i)))).trans ?_
      induction i using Fin.addCases with
      | left i =>
        rw [mixedCurve, if_neg (by rw [hσe, levelHandle_dual]; omega)]
        exact hdual i
      | right i =>
        rw [mixedCurve, if_pos (by rw [hσe, levelHandle_dotted]; exact i.isLt)]
        exact hdot i)
    fun j => (congrArg SimpleClosedCurve.range (hγ' (.inr j))).trans (hrange j)
  refine ⟨p, hp ▸ hgG, _, curvesLink γ hγ, F, place, hR, _, L, eL, hKF, eL.symm, Equiv.refl _,
    hiso, hP, hW, ?_⟩
  rw [hp]
  exact ((hasLooseValue_systemCurve P Q R ΛA ΛB ΛC hR hvis hS hA' hB'
    (HandleModel.ofWord w).collar (HandleModel.ofWord w).preserves_collar).comp_equiv E hcol
    hγ').unique hb hl hcode

end HandleCalculus

end
