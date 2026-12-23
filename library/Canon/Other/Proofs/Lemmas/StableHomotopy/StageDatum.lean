import Canon.Other.Proofs.StableHomotopy.SphereModel

/-!
# The families of spheres over the stages

The stage with one coordinate more holds the universal family of the spheres through that
coordinate. The elements of sign one that fix it are the data of the family's target, which
receives the stage before, compatibly with the reflection in the coordinate `n - 1`. At stage zero
this is the family of `n`-spheres.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- The extended group of the coordinates in `T`, with the elements of sign one that fix the
coordinate `c`. -/
abbrev normalDatum (T : Finset ℕ) (a : ℕ) (hT : Disjoint T (auxiliary a)) (c : T) :
    ThomDatum T where
  K := P.extended T a
  ρ := P.extendedRho T a hT
  continuous_ρ := P.continuous_extendedRho T a hT
  N :=
    { carrier := {g | P.sign T a g = 1 ∧
        ∀ j, (P.extendedRho T a hT g).1 c j = if c = j then 1 else 0}
      mul_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], fun j => by
        simp [Matrix.mul_apply, hx.2, hy.2]⟩
      one_mem' := ⟨map_one _, fun j => by simp [Matrix.one_apply]⟩
      inv_mem' := fun {x} hx => ⟨by simp [hx.1], fun j => by
        rw [map_inv]
        exact ThomDatum.SphereFibration.column_of_row hx.2 j⟩ }
  isClosed_N := by
    have h1 : IsClosed {g : P.extended T a | P.sign T a g = 1} :=
      (isClosed_discrete ({1} : Set ℤˣ)).preimage (continuous_fst.comp continuous_subtype_val)
    have h2 : IsClosed (⋂ j, {g : P.extended T a |
        (P.extendedRho T a hT g).1 c j = if c = j then 1 else 0}) :=
      isClosed_iInter fun j => isClosed_eq ((continuous_apply_apply _ _).comp
        ((P.continuous_matrix _).comp (continuous_snd.comp continuous_subtype_val)))
          continuous_const
    convert h1.inter h2
    ext g
    simp

/-- The inclusion of the extended group of `S` in that of `T`, for a coordinate `c` of `T`
outside `S`. -/
abbrev normalMap {S T : Finset ℕ} {a : ℕ} (hS : Disjoint S (auxiliary a))
    (hT : Disjoint T (auxiliary a)) (h : S ⊆ T) {c : T} (hc : (c : ℕ) ∉ S) :
    (P.extendedDatum S a hS).Map (P.normalDatum T a hT c) where
  coord := coordIncl h
  hom := P.extendedMap a h
  continuous_hom := P.continuous_extendedMap a h
  mem_N g hg := ⟨signToTwo_injective (hg.trans (map_one _).symm),
    fun j => extendedRho_extendedMap_row h hS hT hc g j⟩
  extendsMatrix g := P.extendsMatrix_extendedMap h hS hT g

variable (n j : ℕ)

/-- The coordinate that stage `j + 1` adds to stage `j`. -/
def stageNormal : stageCoords n (j + 1) := ⟨n + 3 + j, by simp [stageCoords]⟩

theorem notMem_stageCoords_iff (x : stageCoords n (j + 1)) :
    (x : ℕ) ∉ stageCoords n j ↔ x = stageNormal n j := by
  obtain ⟨x, hx⟩ := x
  simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx
  simp only [stageNormal, stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  refine ⟨fun h => Subtype.ext ?_, fun e => ?_⟩
  · change x = n + 3 + j
    omega
  · have e' : x = n + 3 + j := congrArg Subtype.val e
    omega

theorem stageNormal_notMem : (stageNormal n j : ℕ) ∉ stageCoords n j :=
  (notMem_stageCoords_iff n j _).2 rfl

theorem last_ne_stageNormal (hn : 0 < n) : (stageNormal n j : ℕ) ≠ n - 1 := by
  simp only [stageNormal]
  omega

/-- The extended group of stage `j + 1`, with the elements of sign one that fix the new
coordinate. -/
abbrev stageDatum : ThomDatum (stageCoords n (j + 1)) :=
  P.normalDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1)) (stageNormal n j)

/-- The family of the spheres in the coordinates of stage `j + 1`. -/
def stageFibration (hn : 0 < n) : (P.stageDatum n j).SphereFibration where
  last := stageNormal n j
  group := (P.sign (stageCoords n (j + 1)) n).ker
  isClosed_group :=
    (isClosed_discrete ({1} : Set ℤˣ)).preimage (continuous_fst.comp continuous_subtype_val)
  mem_N _ := Iff.rfl
  exists_row u hu := by
    obtain ⟨g, hg⟩ := P.exists_pullback_row_of_ne (a := stageNormal n j)
      (b := ⟨n - 1, last_mem_stageCoords hn (j + 1)⟩)
      (fun e => last_ne_stageNormal n j hn (congrArg Subtype.val e)) u hu
    refine ⟨P.toExtended _ n (disjoint_stageCoords n (j + 1)) g, rfl, fun i => ?_⟩
    change (P.extendedRho _ n (disjoint_stageCoords n (j + 1))
      (P.toExtended _ n (disjoint_stageCoords n (j + 1)) g)).1 _ i = u i
    rw [P.coe_extendedRho_toExtended]
    exact hg i

variable {P n}

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

theorem signHom_mem_stageSymmetries (e : ℤˣ) :
    σ.signHom (last_mem_stageCoords hn (j + 1)) e ∈ (P.stageFibration n j hn).symmetries := by
  refine ⟨fun h => ?_, fun i => ?_⟩
  · change P.sign _ n (_ * h * _⁻¹) = 1 ↔ P.sign _ n h = 1
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]
  · change (P.extendedRho _ n (disjoint_stageCoords n (j + 1)) _).1 (stageNormal n j) i = _
    rw [σ.coe_extendedRho_signHom, Matrix.diagonal_apply,
      if_neg (last_ne_stageNormal n j hn)]
    rfl

/-- The reflection in the coordinate `n - 1`, as a symmetry of the spheres of stage `j + 1`. -/
def stageSymmetry : TwoGroup →* (P.stageFibration n j hn).symmetries :=
  ((σ.signHom (last_mem_stageCoords hn (j + 1))).codRestrict _
    (σ.signHom_mem_stageSymmetries j hn)).comp
    (MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩).symm.toMonoidHom

theorem sign_stageSymmetry (g : TwoGroup) :
    signToTwo (P.sign _ n (σ.stageSymmetry j hn g).1) = g := by
  change signToTwo (P.sign _ n (σ.signHom _ _)) = g
  rw [σ.sign_signHom]
  exact (MulEquiv.ofBijective signToTwo
    ⟨signToTwo_injective, signToTwo_surjective⟩).apply_symm_apply g

theorem stageSymmetry_mul_inv_mem (g : TwoGroup) (k₀ : P.extended (stageCoords n j) n)
    (hk : signToTwo (P.sign (stageCoords n j) n k₀) = g) :
    (σ.stageSymmetry j hn g : P.extended (stageCoords n (j + 1)) n) *
      (P.extendedMap n (stageCoords_mono n (Nat.le_succ j)) k₀)⁻¹ ∈ (P.stageDatum n j).N :=
  sign_mul_inv_eq_one (disjoint_stageCoords n (j + 1))
    (signToTwo_injective ((σ.sign_stageSymmetry j hn g).trans hk.symm))
    (σ.stageSymmetry j hn g).2.2
    (extendedRho_extendedMap_row _ (disjoint_stageCoords n j) _ (stageNormal_notMem n j) k₀)

/-- The comparison of stage `j` with the target of the family of spheres of stage `j + 1`. -/
def toStageTarget :
    (P.bulkSequence hn).obj j ⟶
      (P.stageFibration n j hn).borelTarget (σ.stageSymmetry j hn) where
  hom := (P.normalMap (disjoint_stageCoords n j) (disjoint_stageCoords n (j + 1))
    (stageCoords_mono n (Nat.le_succ j)) (stageNormal_notMem n j)).spectrumMap
  comm g := by
    refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
    induction x using Quotient.inductionOn with
    | _ b =>
      exact ThomDatum.SphereFibration.class_point_smul (P.stageFibration n j hn)
        (P.normalMap (disjoint_stageCoords n j) (disjoint_stageCoords n (j + 1))
          (stageCoords_mono n (Nat.le_succ j)) (stageNormal_notMem n j))
        (σ.stageSymmetry j hn g)
        (σ.stageSymmetry_mul_inv_mem j hn g _
          (surjInv_sign (P.sign (stageCoords n j) n) _ g)) b

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
