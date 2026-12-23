/-
An automorphism of the central extension that fixes the moduli space, seen on the surface group.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.TwistedRep
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# From the moduli space to traces

An automorphism of the central extension of a surface group that fixes the centre and every point
of the moduli space descends to an automorphism of the surface group under which the traces of
twisted representations change by scalar factors.

## Main results

* `LowDimensionalTopology.SUn.exists_traceFixing`
-/

open FlatConnection Matrix LowDimensionalTopology.SUnKernel
open scoped commutatorElement Real

noncomputable section

namespace LowDimensionalTopology.SUn

variable {g n : ℕ}

/-- The relator is the product of the commutators. -/
theorem mk_surfaceWord (g : ℕ) :
    FreeGroup.mk (surfaceWord g) = Port.SurfaceWord.orientableWord g := by
  rw [Port.SurfaceWord.orientableWord, List.ofFn_eq_map, surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, ← FreeGroup.mul_mk, ih]
    rfl

/-- The scalar of the central holonomy. -/
def centreScalar (n : ℕ) (d : ZMod n) : ℂ :=
  Complex.exp ((2 * π * d.val / n : ℝ) * Complex.I)

/-- The scalar is a root of unity. -/
theorem centreScalar_pow (d : ZMod n) : centreScalar n d ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pow_zero _
  · rw [centreScalar, ← Complex.exp_nat_mul]
    convert Complex.exp_nat_mul_two_pi_mul_I d.val using 2
    push_cast
    field_simp

/-- The central value is the scalar. -/
theorem coe_specialUnitaryCentre (d : ZMod n) :
    ((specialUnitaryCentre n d : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      centreScalar n d • 1 :=
  rfl

/-- The centre commutes with the extension. -/
theorem centre_commute (y : SurfaceGroupExtension g) :
    Commute (SurfaceGroupExtension.centre g) y := by
  suffices h : y ∈ Subgroup.centralizer {SurfaceGroupExtension.centre g} from
    (Subgroup.mem_centralizer_iff.1 h _ rfl)
  refine PresentedGroup.generated_by _ _ (fun o => Subgroup.mem_centralizer_iff.2 ?_) y
  rintro _ rfl
  cases o with
  | none => rfl
  | some x =>
    have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels g)
      (Set.mem_insert_of_mem _ ⟨x, rfl⟩)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h

/-- Every element of the extension is a word in the generators of the surface group times a power
of the centre. -/
theorem exists_word_mul_centre (y : SurfaceGroupExtension g) :
    ∃ (v : FreeGroup (Fin g × Fin 2)) (e : ℤ), y =
      PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some v) *
        SurfaceGroupExtension.centre g ^ e := by
  let H : Subgroup (SurfaceGroupExtension g) :=
    ((PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)).range ⊔
      Subgroup.zpowers (SurfaceGroupExtension.centre g)
  have hy : y ∈ H := PresentedGroup.generated_by _ H (fun o => by
    cases o with
    | none => exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    | some x => exact Subgroup.mem_sup_left ⟨.of x, by simp [PresentedGroup.of]⟩) y
  have : (Subgroup.zpowers (SurfaceGroupExtension.centre g)).Normal :=
    ⟨fun z hz k => by
      obtain ⟨e, rfl⟩ := hz
      rw [((centre_commute k).symm.zpow_right e).eq, mul_inv_cancel_right]
      exact zpow_mem (Subgroup.mem_zpowers _) e⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨e, rfl⟩, h⟩ := Subgroup.mem_sup_of_normal_right.1 hy
  exact ⟨v, e, h.symm⟩

/-- **An automorphism that fixes the moduli space fixes traces.**  It descends to an endomorphism
of the surface group that changes the traces of twisted representations by factors depending only
on the elements. -/
theorem exists_traceFixing {d : ZMod n} (α : SurfaceGroupExtension.centreAut g)
    (hα : ∀ x : SpecialUnitaryModuli g n d, α • x = x) {r : FreeGroup (Fin g × Fin 2)}
    (hr : FreeGroup.mk (surfaceWord g) = r) :
    ∃ φ : PresentedGroup {r} →* PresentedGroup {r},
      (∀ (w v : FreeGroup (Fin g × Fin 2)) (e : ℤ),
        α.1 (PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w)) =
            PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some v) *
              SurfaceGroupExtension.centre g ^ e →
          φ (PresentedGroup.mk {r} w) = PresentedGroup.mk {r} v) ∧
      TraceFixing (Fin n) (centreScalar n d) r φ := by
  subst hr
  set r := FreeGroup.mk (surfaceWord g)
  set J := SurfaceGroupExtension.centre g
  let lift : FreeGroup (Fin g × Fin 2) →* SurfaceGroupExtension g :=
    (PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)
  let toS : SurfaceGroupExtension g →* PresentedGroup {r} :=
    SurfaceGroupExtension.toSurfaceGroup g
  have hJ : toS J = 1 := by
    show PresentedGroup.toGroup _ (PresentedGroup.of none) = 1
    rw [PresentedGroup.toGroup.of]
    rfl
  have htoS : ∀ v, toS (lift v) = PresentedGroup.mk {r} v := DFunLike.congr_fun
    (f := toS.comp lift) (g := PresentedGroup.mk {r}) (FreeGroup.ext_hom _ _ fun x => by
      show toS (PresentedGroup.mk _ (FreeGroup.map some (.of x))) = _
      rw [FreeGroup.map.of]
      exact PresentedGroup.toGroup.of _)
  have hrel : lift r = J := by
    have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels g) (Set.mem_insert _ _)
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  let F : FreeGroup (Fin g × Fin 2) →* PresentedGroup {r} :=
    (toS.comp α.1.toMonoidHom).comp lift
  have hF : FreeGroup.lift (fun x => F (.of x)) = F := FreeGroup.ext_hom _ _ fun x => by simp
  have hφr : ∀ s ∈ ({r} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => F (.of x)) s = 1 := fun s hs => by
    rw [Set.mem_singleton_iff.1 hs, hF]
    show toS (α.1 (lift r)) = 1
    rw [hrel, show α.1 J = J from α.2, hJ]
  let φ : PresentedGroup {r} →* PresentedGroup {r} := PresentedGroup.toGroup hφr
  have hφ : ∀ w, φ (PresentedGroup.mk {r} w) = toS (α.1 (lift w)) := DFunLike.congr_fun
    (f := φ.comp (PresentedGroup.mk {r})) (g := F)
    (FreeGroup.ext_hom _ _ fun x => PresentedGroup.toGroup.of hφr)
  have hfirst : ∀ (w v : FreeGroup (Fin g × Fin 2)) (e : ℤ), α.1 (lift w) = lift v * J ^ e →
      φ (PresentedGroup.mk {r} w) = PresentedGroup.mk {r} v := fun w v e h => by
    rw [hφ, h, map_mul, map_zpow, hJ, _root_.one_zpow, mul_one, htoS]
  refine ⟨φ, hfirst, fun w w' hw => ?_⟩
  have hζ : centreScalar n d ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨v, e, hv⟩ := exists_word_mul_centre (α.1 (lift w))
  have hvw : w' * v⁻¹ ∈ Subgroup.normalClosure ({r} : Set (FreeGroup (Fin g × Fin 2))) := by
    refine PresentedGroup.mk_eq_one_iff.1 ?_
    rw [map_mul, map_inv, hw, hfirst w v e hv, mul_inv_cancel]
  obtain ⟨j, hj⟩ := exists_zpow_of_mem_normalClosure (κ := Fin n) hζ hvw
  refine ⟨centreScalar n d ^ j * (centreScalar n d ^ e)⁻¹,
    mul_ne_zero (zpow_ne_zero _ hζ) (inv_ne_zero (zpow_ne_zero _ hζ)), fun σ hσ => ?_⟩
  -- the point of the variety
  set z : specialUnitaryGroup (Fin n) ℂ := (specialUnitaryCentre n d).1
  let ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ :=
    fun o => o.elim z fun x => σ (.of x)
  have hρσ : ∀ u, FreeGroup.lift ρ (FreeGroup.map some u) = σ u := DFunLike.congr_fun
    (f := (FreeGroup.lift ρ).comp (FreeGroup.map some)) (g := σ)
    (FreeGroup.ext_hom _ _ fun x => by simp [ρ])
  have hσr : σ r = z := Subtype.ext (hσ.trans (coe_specialUnitaryCentre d).symm)
  have hmem : ρ ∈ centralHolonomyVariety g _ (specialUnitaryCentre n d) := by
    refine ⟨?_, rfl⟩
    rintro s (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, hρσ, hσr]
      exact mul_inv_cancel z
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ρ, Option.elim_none, Option.elim_some]
      have hc : σ (.of x) * z = z * σ (.of x) :=
        Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 _
      rw [← hc]
      group
  let pt : centralHolonomyVariety g _ (specialUnitaryCentre n d) := ⟨ρ, hmem⟩
  obtain ⟨k, hk⟩ := Quotient.exact' (hα (Quotient.mk'' pt))
  set R := PresentedGroup.toGroup hmem.1
  set k' := ConjAct.ofConjAct k
  have hR : R.comp α⁻¹.1.toMonoidHom = (MulAut.conj k').toMonoidHom.comp R :=
    PresentedGroup.ext fun o => by
      have := congrFun (congrArg Subtype.val hk) o
      show R (α⁻¹.1 (PresentedGroup.of o)) = k' * R (PresentedGroup.of o) * k'⁻¹
      rw [show R (PresentedGroup.of o) = ρ o from PresentedGroup.toGroup.of _]
      exact this.symm
  have hy : R (lift w) = k' * R (α.1 (lift w)) * k'⁻¹ := by
    have h := DFunLike.congr_fun hR (α.1 (lift w))
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
    rwa [Subgroup.coe_inv, MulAut.inv_apply_self] at h
  have hlift : ∀ u, R (lift u) = σ u := fun u => by
    show R (PresentedGroup.mk _ (FreeGroup.map some u)) = _
    rw [← hρσ]
    exact DFunLike.congr_fun (f := R.comp (PresentedGroup.mk _)) (g := FreeGroup.lift ρ)
      (FreeGroup.ext_hom _ _ fun o => by
        rw [FreeGroup.lift_apply_of]
        exact PresentedGroup.toGroup.of hmem.1) _
  have hv' : α.1 (lift w) = lift v * J ^ e := hv
  rw [hlift, hv', map_mul, map_zpow, hlift, show R J = z from PresentedGroup.toGroup.of _] at hy
  have htr : Matrix.trace (σ w : Matrix (Fin n) (Fin n) ℂ) =
      centreScalar n d ^ e * Matrix.trace (σ v : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hy]
    show Matrix.trace ((k' : Matrix (Fin n) (Fin n) ℂ) *
      ((σ v : Matrix (Fin n) (Fin n) ℂ) * ((z ^ e : specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)) * star (k' : Matrix (Fin n) (Fin n) ℂ)) = _
    have hzv : ((σ r ^ e : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        centreScalar n d ^ e • 1 := by
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg e
      · rw [zpow_natCast, SubmonoidClass.coe_pow, show (σ r : Matrix (Fin n) (Fin n) ℂ) = _ from hσ,
          smul_pow, one_pow, zpow_natCast]
      · rw [_root_.zpow_neg, zpow_natCast]
        show star ((σ r ^ m : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = _
        rw [SubmonoidClass.coe_pow, show (σ r : Matrix (Fin n) (Fin n) ℂ) = _ from hσ, smul_pow,
          one_pow, star_smul, star_one, _root_.zpow_neg, zpow_natCast, ← inv_pow, star_pow]
        congr 2
        rw [centreScalar, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
        simp [map_ofNat]
    rw [← hσr, hzv, trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff'.1
      (mem_specialUnitaryGroup_iff.1 k'.2).1, one_mul, Matrix.mul_smul, mul_one, trace_smul,
      smul_eq_mul]
  have hw' : (σ w' : Matrix (Fin n) (Fin n) ℂ) =
      centreScalar n d ^ j • (σ v : Matrix (Fin n) (Fin n) ℂ) := by
    rw [show w' = w' * v⁻¹ * v by group, map_mul]
    show (σ (w' * v⁻¹) : Matrix (Fin n) (Fin n) ℂ) * _ = _
    rw [hj σ hσ, Matrix.smul_mul, one_mul]
  rw [hw', trace_smul, smul_eq_mul, htr, mul_assoc,
    inv_mul_cancel_left₀ (zpow_ne_zero e hζ)]

end LowDimensionalTopology.SUn
