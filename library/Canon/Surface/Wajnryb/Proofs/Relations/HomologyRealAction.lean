/-
The mapping class group of the standard surface on real first homology.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.MeyerChainValue
import Canon.Surface.Wajnryb.Proofs.Relations.ChainHomology
import Canon.Surface.Wajnryb.Proofs.Relations.Realised
import Canon.Surface.Wajnryb.Proofs.Stabiliser.ModelGeneration
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.Units.Hom

/-!
# Mapping classes of the standard surface as symplectic maps

In the coordinates of first homology a mapping class of the standard surface acts on
`Fin g ⊕ Fin g → ℝ`; the twists of the configuration act as the transvections along the chain,
and they generate, so every class is an isometry of the standard form.  Meyer's signature pulled
back along this action is a cocycle of chain value four, on the standard surface and so, by
`Surface.Wajnryb.exists_homeoModEquiv_model`, on every closed oriented surface.

## Main results

* `Canon.StandardSurface.TwistPairs.exists_realAction`: the action.
* `Surface.Wajnryb.exists_cocycle_chainValue`: a cocycle of chain value four.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Function
open Canon.HandlebodyProfile
open scoped Manifold ContDiff

namespace Surface.Chain

variable {g : ℕ}

/-- A vector of integers read in the reals. -/
def castVec (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℝ := fun j => (v j : ℝ)

/-- An endomorphism of the integer module extended to the reals. -/
def realExtension (g : ℕ) :
    AddMonoid.End (Fin g ⊕ Fin g → ℤ) →* Module.End ℝ (Fin g ⊕ Fin g → ℝ) where
  toFun f := Matrix.toLinAlgEquiv'
    ((LinearMap.toMatrixAlgEquiv' (AddMonoidHom.toIntLinearMap f)).map (Int.castRingHom ℝ))
  map_one' := by
    rw [show AddMonoidHom.toIntLinearMap (1 : AddMonoid.End (Fin g ⊕ Fin g → ℤ)) =
      (1 : Module.End ℤ (Fin g ⊕ Fin g → ℤ)) from rfl, map_one]
    simp
  map_mul' f f' := by
    rw [show AddMonoidHom.toIntLinearMap (f * f') =
      (AddMonoidHom.toIntLinearMap f : Module.End ℤ (Fin g ⊕ Fin g → ℤ)) *
        AddMonoidHom.toIntLinearMap f' from rfl, map_mul, Matrix.map_mul, map_mul]

/-- The extension agrees with the endomorphism on vectors of integers. -/
theorem realExtension_castVec (f : AddMonoid.End (Fin g ⊕ Fin g → ℤ)) (v : Fin g ⊕ Fin g → ℤ) :
    realExtension g f (castVec v) = castVec (f v) := by
  show Matrix.toLinAlgEquiv' _ (castVec v) = _
  rw [Matrix.toLinAlgEquiv'_apply]
  funext j
  show _ = Int.castRingHom ℝ (AddMonoidHom.toIntLinearMap f v j)
  rw [show AddMonoidHom.toIntLinearMap f v =
      Matrix.mulVec (LinearMap.toMatrixAlgEquiv' (AddMonoidHom.toIntLinearMap f)) v by
    rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'],
    RingHom.map_mulVec]
  rfl

/-- Casting a class of the chain. -/
theorem castVec_vector (i : ℕ) : castVec (vector ℤ g i) = vector ℝ g i := by
  funext j
  rcases i with _ | i
  · rcases j with j | j <;> simp [castVec, vector, round]
  · rcases j with j | j <;>
      by_cases h : i % 2 = 0 <;> simp [castVec, vector, round, across, h]

/-- Casting commutes with the standard form. -/
theorem form_castVec (v w : Fin g ⊕ Fin g → ℤ) :
    form ℝ g (castVec v) (castVec w) = (form ℤ g v w : ℤ) := by
  simp [form_apply, castVec]

/-- Casting commutes with the twists. -/
theorem castVec_twist (i : ℕ) (v : Fin g ⊕ Fin g → ℤ) :
    castVec (twist ℤ g i v) = twist ℝ g i (castVec v) := by
  rw [twist_apply, twist_apply, ← castVec_vector, form_castVec]
  funext j
  simp [castVec]

end Surface.Chain

namespace Canon.StandardSurface.TwistPairs

open _root_.Surface.Chain

variable {g : ℕ} (D : TwistPairs g)

/-- **The action on real homology.**  Mapping classes of the standard surface act by isometries
of the standard form, the twists of the configuration as the transvections along the chain. -/
theorem exists_realAction (hg : 2 ≤ g) :
    ∃ ρ : _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) →*
        ((Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] (Fin g ⊕ Fin g → ℝ)),
      (∀ a v w, form ℝ g (ρ a v) (ρ a w) = form ℝ g v w) ∧
      ∀ i ≤ 2 * g, ∀ v, ρ (D.twist i) v = _root_.Surface.Chain.twist ℝ g i v := by
  let ψ : ModuleCat.of ℤ ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  obtain ⟨Φ, e, hΦ, he⟩ := exists_homologyChart (g := g) ψ
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  let act : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)) →
      AddMonoid.End (Fin g ⊕ Fin g → ℤ) := fun f => e.symm.toAddMonoidHom.comp
    ((F.map (TopCat.ofHom ((f : Surface g ≃ₜ Surface g) :
      C(Surface g, Surface g)))).hom.toAddMonoidHom.comp e.toAddMonoidHom)
  let act' : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)) →*
      AddMonoid.End (Fin g ⊕ Fin g → ℤ) :=
    { toFun := act
      map_one' := by
        refine AddMonoidHom.ext fun v => ?_
        show e.symm ((F.map (𝟙 (TopCat.of (Surface g)))).hom (e v)) = v
        rw [F.map_id]
        exact e.symm_apply_apply v
      map_mul' := fun f f' => by
        refine AddMonoidHom.ext fun v => ?_
        show e.symm ((F.map
            (TopCat.ofHom ((f' : Surface g ≃ₜ Surface g) : C(Surface g, Surface g)) ≫
              TopCat.ofHom ((f : Surface g ≃ₜ Surface g) : C(Surface g, Surface g)))).hom (e v)) =
          e.symm ((F.map (TopCat.ofHom ((f : Surface g ≃ₜ Surface g) :
            C(Surface g, Surface g)))).hom (e (e.symm _)))
        rw [F.map_comp, e.apply_symm_apply]
        rfl }
  have hkill : Homeomorph.isotopicToOne (_root_.Surface.homeoGroup (leftOrientation g)
      (∅ : Set (Surface g))) ≤ act'.ker := fun f hf => by
    obtain ⟨H⟩ := Homeomorph.mem_isotopicToOne.1 hf
    have hmap : F.map (TopCat.ofHom ((f : Surface g ≃ₜ Surface g) : C(Surface g, Surface g))) =
        F.map (𝟙 (TopCat.of (Surface g))) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom ((f : Surface g ≃ₜ Surface g) : C(Surface g, Surface g)))
        (g := 𝟙 (TopCat.of (Surface g))) H.toHomotopy (ModuleCat.of ℤ ℤ) 1
    refine MonoidHom.mem_ker.2 (AddMonoidHom.ext fun v => ?_)
    show e.symm ((F.map _).hom (e v)) = v
    rw [hmap, F.map_id]
    exact e.symm_apply_apply v
  let hom : _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) →*
      Module.End ℝ (Fin g ⊕ Fin g → ℝ) :=
    (realExtension g).comp (QuotientGroup.lift _ act' hkill)
  let ρ := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ _).toMonoidHom.comp hom.toHomUnits
  have htwist : ∀ i ≤ 2 * g, ∀ v, ρ (D.twist i) v = _root_.Surface.Chain.twist ℝ g i v := by
    intro i hi
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (D.twist i)
    have hint : ∀ v, act f v = _root_.Surface.Chain.twist ℤ g i v := fun v =>
      (congrArg e.symm (D.map_homologyChart ψ hΦ he hg hi hf v)).trans (e.symm_apply_apply _)
    suffices h : realExtension g (act f) = (_root_.Surface.Chain.twist ℝ g i).toLinearMap by
      intro v
      rw [← hf]
      exact LinearMap.congr_fun h v
    refine (Pi.basisFun ℝ (Fin g ⊕ Fin g)).ext fun j => ?_
    have hj : Pi.basisFun ℝ (Fin g ⊕ Fin g) j = castVec (Pi.single j 1) := by
      funext k
      simp [castVec, Pi.single_apply]
    rw [hj, realExtension_castVec, hint, castVec_twist]
    rfl
  refine ⟨ρ, ?_, htwist⟩
  let T : Subgroup (_root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g))) :=
    { carrier := {a | ∀ v w, form ℝ g (ρ a v) (ρ a w) = form ℝ g v w}
      one_mem' := fun v w => by rw [map_one]; rfl
      mul_mem' := fun {a b} ha hb v w => by
        rw [map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
      inv_mem' := fun {a} ha v w => by
        have h := ha (ρ a⁻¹ v) (ρ a⁻¹ w)
        rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel,
          map_one] at h
        exact h.symm }
  have htop := closure_twists_stdCurve_eq_top (g := g) hg
    (T := fun i : Fin (2 * g + 1) => D.twist i) fun i => D.isLeftDehnTwist i (by omega)
  intro a
  have ha : a ∈ T := by
    refine (Subgroup.closure_le T).2 ?_ (htop ▸ Subgroup.mem_top a)
    rintro _ ⟨i, rfl⟩ v w
    rw [htwist i (by omega), htwist i (by omega), form_twist]
  exact ha

end Canon.StandardSurface.TwistPairs

namespace Surface.Wajnryb

open Surface.Chain
open MeyerValue (ActsAs curveVec chainGram combo)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **A cocycle of chain value four** on every closed oriented surface. -/
theorem exists_cocycle_chainValue (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i))
    (R : Relations g fun i => T (Fin.ofNat _ i)) :
    ∃ τ : GroupTwoCocycle (HomeoMod Sg.orientation (∅ : Set S)) ℤ, R.chainValue τ = 4 := by
  obtain ⟨D, E, hE⟩ := exists_homeoModEquiv_model Sg hg hc hN hT
  obtain ⟨ρ, hρ, htwist⟩ := D.exists_realAction (by omega : 2 ≤ g)
  set B : LinearMap.BilinForm ℝ (Fin g ⊕ Fin g → ℝ) := -form ℝ g with hB
  let ρ' := ρ.comp E.symm.toMonoidHom
  have halt : B.IsAlt := fun v => by simp [hB, form_isAlt.self_eq_zero]
  have hnd : B.Nondegenerate := by
    refine ⟨fun v h => ?_, fun v h => ?_⟩
    · exact eq_zero_of_form_eq_zero fun w => by simpa [hB] using h w
    · refine eq_zero_of_form_eq_zero fun w => ?_
      rw [← form_isAlt.neg_eq w v]
      simpa [hB] using h w
  have hiso : ∀ a v w, B (ρ' a v) (ρ' a w) = B v w := fun a v w =>
    congrArg Neg.neg (hρ (E.symm a) v w)
  let τ : GroupTwoCocycle (HomeoMod Sg.orientation (∅ : Set S)) ℤ :=
    ⟨fun a b => LinearMap.BilinForm.meyerFormSig B (ρ' a) (ρ' b), fun a b b' => by
      rw [map_mul, map_mul]
      exact (LinearMap.BilinForm.meyerFormSig_cocycle halt hnd (hiso a) (hiso b) (hiso b')).trans
        (add_comm _ _)⟩
  have hcombo : ∀ i ≤ 6,
      combo (fun j : Fin 6 => vector ℝ g (j + 1)) (curveVec i) = vector ℝ g i := fun i hi => by
    interval_cases i <;> simp [combo, curveVec, Fin.sum_univ_succ, vector_zero]
  refine ⟨τ, ?_⟩
  rw [R.chainValue_meyer (v := fun j : Fin 6 => vector ℝ g (j + 1)) (s := 1) halt hnd ρ' hiso
    (fun i j => ?_) (Or.inl rfl) (fun i hi v => ?_) τ fun _ _ => rfl, mul_one]
  · rw [show B (vector ℝ g (i + 1)) (vector ℝ g (j + 1)) =
      -form ℝ g (vector ℝ g (i + 1)) (vector ℝ g (j + 1)) from rfl]
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · by_cases h' : (i : ℕ) + 1 = j
      · rw [chainGram, if_pos h', ← h', form_vector_succ (by omega) (by omega)]
        simp
      · rw [chainGram, if_neg h', if_neg (by omega),
          form_vector_eq_zero (by omega) (by omega) (by omega)]
        simp
    · rw [chainGram, if_neg (by omega), if_neg (by omega), h, form_isAlt.self_eq_zero]
      simp
    · by_cases h' : (j : ℕ) + 1 = i
      · rw [chainGram, if_neg (by omega), if_pos h', ← form_isAlt.neg_eq, ← h',
          form_vector_succ (by omega) (by omega)]
        simp
      · rw [chainGram, if_neg (by omega), if_neg h', ← form_isAlt.neg_eq,
          form_vector_eq_zero (by omega) (by omega) (by omega)]
        simp
  · have hx : ρ' (T (Fin.ofNat _ i)) = ρ (D.twist i) := by
      show ρ (E.symm (T (Fin.ofNat _ i))) = _
      rw [← hE i (by omega)]
      exact congrArg ρ (E.symm_apply_apply (D.twist i))
    rw [hx, htwist i (by omega), twist_apply, hcombo i hi, hB, LinearMap.neg_apply,
      LinearMap.neg_apply, Int.cast_one, one_mul, form_isAlt.neg_eq]

end Surface.Wajnryb

end
