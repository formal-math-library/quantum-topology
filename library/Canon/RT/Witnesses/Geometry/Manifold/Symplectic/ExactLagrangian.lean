import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.Topology.Sheaves.Sheafify

open CategoryTheory Limits TopologicalSpace Opposite TopCat Manifold
open scoped Manifold ContDiff

noncomputable section

namespace RT.Witnesses.Geometry.Manifold.Symplectic.ExactLagrangian

/-- The plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The constant presheaf `ℚ` on `ℝ²`. -/
abbrev constPresheaf : (TopCat.of E2).Presheaf (ModuleCat.{0} ℚ) :=
  (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The constant sheaf `ℚ` on `ℝ²`, the sheafification of `constPresheaf`. -/
abbrev constSheaf : (TopCat.of E2).Sheaf (ModuleCat.{0} ℚ) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of E2)) (ModuleCat.{0} ℚ)).obj constPresheaf

/-- The restriction of the constant sheaf to an open `U` is constant (restriction along the open
embedding commutes with sheafification). -/
theorem isConstant_sheafRestrict_constSheaf (U : Opens (TopCat.of E2)) :
    (U.sheafRestrict.obj constSheaf).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology (TopCat.of E2)) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := TopCat.of E2)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} ℚ)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology (TopCat.of E2))).app
        ((Functor.const _).obj (ModuleCat.of ℚ ℚ))).symm

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant presheaf is `ℚ` (the neighbourhoods form a connected category). -/
def presheafStalkIso (t : E2) : constPresheaf.stalk t ≅ ModuleCat.of ℚ ℚ :=
  colimit.isoColimitCocone ⟨constCocone _ _, isColimitConstCocone _ _⟩

attribute [local instance] IsFiltered.isConnected in
/-- The presheaf germ of `1` is `1`. -/
theorem presheafStalkIso_germ (t : E2) :
    (presheafStalkIso t).hom.hom ((constPresheaf.germ ⊤ t trivial).hom (1 : ℚ)) = 1 := by
  have h := colimit.isoColimitCocone_ι_hom
    (⟨constCocone _ _, isColimitConstCocone _ _⟩ : ColimitCocone ((OpenNhds.inclusion
      (t : TopCat.of E2)).op ⋙ constPresheaf)) (op ⟨⊤, trivial⟩)
  exact congrArg (fun f => f.hom (1 : ℚ)) h

/-- Sheafification does not change stalks. -/
def sheafStalkIso (t : E2) : constPresheaf.stalk t ≅ constSheaf.presheaf.stalk t :=
  @asIso _ _ _ _ ((Presheaf.stalkFunctor (ModuleCat.{0} ℚ) (X := TopCat.of E2) t).map
    (toSheafify (Opens.grothendieckTopology (TopCat.of E2)) constPresheaf))
    (Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := TopCat.of E2) t (ModuleCat.{0} ℚ)
      constPresheaf)

/-- The stalk of the constant sheaf `ℚ` at `t` is `ℚ`. -/
def stalkIso (t : E2) : constSheaf.presheaf.stalk t ≅ ModuleCat.of ℚ ℚ :=
  (sheafStalkIso t).symm ≪≫ presheafStalkIso t

/-- The global section `1` of the constant sheaf. -/
def globalOne : constSheaf.presheaf.obj (op ⊤) :=
  (toSheafify (Opens.grothendieckTopology (TopCat.of E2)) constPresheaf).app (op ⊤) (1 : ℚ)

/-- The germ of the global section `1` is the generator `1` of every stalk. -/
theorem germ_globalOne (t : E2) :
    (constSheaf.presheaf.germ ⊤ t trivial).hom globalOne = (stalkIso t).inv.hom (1 : ℚ) := by
  have h1 : (constSheaf.presheaf.germ ⊤ t trivial).hom globalOne =
      (sheafStalkIso t).hom.hom ((constPresheaf.germ ⊤ t trivial).hom (1 : ℚ)) := by
    unfold globalOne sheafStalkIso
    erw [asIso_hom]
    exact (Presheaf.stalkFunctor_map_germ_apply (F := constPresheaf) (G := constSheaf.presheaf) ⊤ t
      trivial (toSheafify (Opens.grothendieckTopology (TopCat.of E2)) constPresheaf) (1 : ℚ)).symm
  have key : (stalkIso t).hom.hom ((constSheaf.presheaf.germ ⊤ t trivial).hom globalOne) = 1 := by
    rw [h1]
    change (presheafStalkIso t).hom.hom ((sheafStalkIso t).inv.hom
      ((sheafStalkIso t).hom.hom ((constPresheaf.germ ⊤ t trivial).hom (1 : ℚ)))) = 1
    rw [Iso.hom_inv_id_apply]
    exact presheafStalkIso_germ t
  rw [← key]
  exact (Iso.hom_inv_id_apply (stalkIso t) _).symm

/-- The projection `π : ℝ² → ℝ`, `(x, y) ↦ x`. -/
def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

/-- `dπ_t = π`. -/
theorem mfderiv_proj0 (t : E2) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t = proj0 :=
  ContinuousLinearMap.mfderiv_eq _

/-- The fibre `ker dπ_t`. -/
abbrev fibreKer (t : E2) := LinearMap.ker (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t).toLinearMap

/-- The vertical vector `e₂ ∈ ker dπ_t`. -/
def e2 (t : E2) : fibreKer t :=
  ⟨show E2 from EuclideanSpace.single 1 1, by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t (EuclideanSpace.single 1 1) = 0
    rw [mfderiv_proj0]
    show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) 0 = 0
    simp⟩

/-- `e₂ = (0, 1)`. -/
theorem coe_e2 (t : E2) : (show E2 from (e2 t).1) = EuclideanSpace.single 1 1 := rfl

/-- Every vector of `ker dπ_t` is `v₂ e₂`. -/
theorem eq_smul_e2 (t : E2) (v : fibreKer t) : v = (show E2 from v.1) 1 • e2 t := by
  have h0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t v.1 = 0 := v.2
  rw [mfderiv_proj0] at h0
  have h1 : (show E2 from v.1) 0 = 0 := h0
  apply Subtype.ext
  change (show E2 from v.1) = (show E2 from v.1) 1 • (show E2 from (e2 t).1)
  rw [coe_e2]
  ext i
  fin_cases i
  · simpa using h1
  · simp

/-- The fibre dimension `dim ℝ² - dim ℝ` is `1`. -/
theorem fibreIndex : 1 = Module.finrank ℝ E2 - Module.finrank ℝ ℝ := by simp

/-- The basis `(e₂)` of `ker dπ_t`. -/
def fibreBasis (t : E2) :
    Module.Basis (Fin (Module.finrank ℝ E2 - Module.finrank ℝ ℝ)) ℝ (fibreKer t) :=
  (Module.Basis.mk (v := fun _ : Fin 1 => e2 t)
    (linearIndependent_unique_iff.mpr fun h => by
      have := congrArg (fun v : fibreKer t => (show E2 from v.1) 1) h
      change (1 : ℝ) = (0 : E2) 1 at this
      simp at this)
    (fun v _ => by
      rw [eq_smul_e2 t v]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_of_mem ⟨0, rfl⟩))).reindex
    (finCongr fibreIndex)

/-- The basis vector is `e₂`. -/
theorem fibreBasis_apply (t : E2) (j) : fibreBasis t j = e2 t := by
  simp [fibreBasis]

open Classical in
/-- The sign of an orientation of `ker dπ_t` against `e₂`. -/
def orientSign (t : E2) (o : Orientation ℝ (fibreKer t) (Fin (Module.finrank ℝ E2 -
    Module.finrank ℝ ℝ))) : ℚ :=
  if o = (fibreBasis t).orientation then 1 else -1

/-- The sign is odd in the orientation. -/
theorem orientSign_neg (t : E2) (o) : orientSign t (-o) = -orientSign t o := by
  classical
  rcases (fibreBasis t).orientation_eq_or_eq_neg o with rfl | rfl
  · rw [orientSign, if_neg (Module.Ray.ne_neg_self _).symm, orientSign, if_pos rfl]
  · have hnn : - -(fibreBasis t).orientation = (fibreBasis t).orientation :=
      @neg_neg (Orientation ℝ (fibreKer t) (Fin (Module.finrank ℝ E2 - Module.finrank ℝ ℝ)))
        Module.Ray.instInvolutiveNeg _
    rw [hnn, orientSign, if_pos rfl, orientSign, if_neg (Module.Ray.ne_neg_self _).symm,
      _root_.neg_neg]

/-- The sign squares to `1`. -/
theorem orientSign_mul_self (t : E2) (o) : orientSign t o * orientSign t o = 1 := by
  unfold orientSign
  split_ifs <;> norm_num

/-- The generator of the stalk of `ω_{T/Y}` at `t` for the orientation `o`: `± 1`. -/
def orientGen (t : E2) (o : Orientation ℝ (fibreKer t) (Fin (Module.finrank ℝ E2 -
    Module.finrank ℝ ℝ))) : constSheaf.presheaf.stalk t :=
  orientSign t o • (stalkIso t).inv.hom (1 : ℚ)

/-- The generators are nonzero. -/
theorem orientGen_ne_zero (t : E2) (o) : orientGen t o ≠ 0 := by
  intro h
  have h1 := congrArg (stalkIso t).hom.hom h
  rw [orientGen, map_smul, Iso.inv_hom_id_apply, map_zero, smul_eq_mul, mul_one] at h1
  have h2 := orientSign_mul_self t o
  rw [h1, zero_mul] at h2
  exact zero_ne_one h2

/-- The relative orientation local system `ω_{ℝ²/ℝ}` of `π : ℝ² → ℝ`, `(x, y) ↦ x`, with
coefficients in `ℚ`: the constant sheaf `ℚ`, generated at `t` by `± 1` according to whether the
orientation of the fibre `ker dπ_t = ℝ e₂` agrees with `e₂`. -/
def omegaProj0 : RelativeOrientationLocalSystem 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ℚ proj0 where
  sheaf := constSheaf
  isLocallyConstant _ := ⟨⊤, trivial, isConstant_sheafRestrict_constSheaf ⊤⟩
  finiteDimensional_stalk t := Module.Finite.equiv (stalkIso t).toLinearEquiv.symm
  gen := orientGen
  gen_neg t o := by rw [orientGen, orientGen, orientSign_neg, neg_smul]
  gen_ne_zero := orientGen_ne_zero
  exists_smul_gen t o v := ⟨(stalkIso t).hom.hom v * orientSign t o, by
    rw [orientGen, smul_smul, mul_assoc, orientSign_mul_self, mul_one, ← map_smul, smul_eq_mul,
      mul_one]
    exact (Iso.hom_inv_id_apply (stalkIso t) v).symm⟩
  locally_gen _ := ⟨⊤, trivial, globalOne, fun _ _ => EuclideanSpace.single 1 1,
    continuousOn_const, fun t ht => ⟨fibreBasis t, fun j => by
      rw [fibreBasis_apply,
        ← Bundle.Trivialization.symmL_apply (R := ℝ) _ (by simp [chartAt_self_eq]),
        TangentBundle.symmL_model_space]
      rfl, by
      rw [orientGen, orientSign, if_pos rfl, one_smul]
      exact germ_globalOne t⟩⟩

end RT.Witnesses.Geometry.Manifold.Symplectic.ExactLagrangian
