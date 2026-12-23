import Canon.AlgebraicGeometry.Stack.BunG.Parahoric
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Parahoric

section Tower

variable (A : ℕ → CommRingCat.{0}) (f : ∀ n, A (n + 1) ⟶ A n) (r : ∀ n, ℚ[X] →+* A n)
  (hker : ∀ n, RingHom.ker (r n) = Ideal.span {X ^ (n + 1)})
  (hsurj : ∀ n, Function.Surjective (r n)) (hf : ∀ n p, f n (r (n + 1) p) = r n p)

include hker in
/-- `r_n p = r_n q` iff `p` and `q` agree up to degree `n`. -/
theorem r_eq_iff (n : ℕ) (p q : ℚ[X]) :
    r n p = r n q ↔ ∀ d < n + 1, p.coeff d = q.coeff d := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hker, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

/-- `ℚ[[t]] → A_n`, `F ↦ r_n(F mod tⁿ⁺¹)`. -/
def truncHom (n : ℕ) : PowerSeries ℚ →+* A n where
  toFun F := r n (PowerSeries.trunc (n + 1) F)
  map_one' := by rw [PowerSeries.trunc_one, map_one]
  map_mul' F G := by
    rw [← map_mul]
    refine (r_eq_iff A r hker n _ _).2 fun d hd => ?_
    rw [← PowerSeries.trunc_trunc_mul_trunc, PowerSeries.coeff_trunc, if_pos hd,
      ← Polynomial.coe_mul, Polynomial.coeff_coe]
  map_zero' := by rw [map_zero, map_zero]
  map_add' F G := by rw [map_add, map_add]

theorem truncHom_apply (n : ℕ) (F : PowerSeries ℚ) :
    truncHom A r hker n F = r n (PowerSeries.trunc (n + 1) F) := rfl

include hf in
theorem f_truncHom (n : ℕ) (F : PowerSeries ℚ) :
    f n (truncHom A r hker (n + 1) F) = truncHom A r hker n F := by
  rw [truncHom_apply, hf, truncHom_apply]
  refine (r_eq_iff A r hker n _ _).2 fun d hd => ?_
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hd, if_pos (by omega)]

/-- The cone `ℚ[[t]] → A_n` over the tower. -/
def truncCone : Cone (Functor.ofOpSequence f) where
  pt := CommRingCat.of (PowerSeries ℚ)
  π := NatTrans.ofOpSequence (fun n => CommRingCat.ofHom (truncHom A r hker n)) fun n => by
    ext F
    simp only [Functor.const_obj_obj, Functor.const_obj_map,
      Functor.ofOpSequence_map_homOfLE_succ]
    exact (f_truncHom A f r hker hf n F).symm

/-- The comparison map `ℚ[[t]] → lim A_n`. -/
def toLimit : CommRingCat.of (PowerSeries ℚ) ⟶ limit (Functor.ofOpSequence f) :=
  limit.lift _ (truncCone A f r hker hf)

theorem π_toLimit (n : ℕ) (F : PowerSeries ℚ) :
    limit.π (Functor.ofOpSequence f) (op n) (toLimit A f r hker hf F) = truncHom A r hker n F := by
  exact congrArg (fun g => g.hom F) (limit.lift_π (truncCone A f r hker hf) (op n))

theorem toLimit_injective : Function.Injective (toLimit A f r hker hf) := fun F G h => by
  ext d
  have h' := congrArg (limit.π (Functor.ofOpSequence f) (op d)) h
  rw [π_toLimit, π_toLimit, truncHom_apply, truncHom_apply] at h'
  have := (r_eq_iff A r hker d _ _).1 h' d (by omega)
  rwa [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos (by omega)]
    at this

include hsurj in
theorem toLimit_surjective : Function.Surjective (toLimit A f r hker hf) := fun a => by
  choose p hp using fun n => hsurj n (limit.π (Functor.ofOpSequence f) (op n) a)
  have hstep : ∀ n, ∀ d < n + 1, (p (n + 1)).coeff d = (p n).coeff d := fun n => by
    refine (r_eq_iff A r hker n _ _).1 ?_
    rw [← hf, hp, hp]
    have h := congrArg (fun g => g.hom a)
      (limit.w (Functor.ofOpSequence f) (homOfLE (Nat.le_add_right n 1)).op)
    simp only [Functor.ofOpSequence_map_homOfLE_succ] at h
    exact h
  have hmono : ∀ n k, ∀ d < n + 1, (p (n + k)).coeff d = (p n).coeff d := fun n k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => exact fun d hd => (hstep (n + k) d (by omega)).trans (ih d hd)
  refine ⟨PowerSeries.mk fun d => (p d).coeff d, Concrete.limit_ext _ _ _ fun j => ?_⟩
  induction j using Opposite.rec with | op n => ?_
  rw [π_toLimit, ← hp, truncHom_apply]
  refine (r_eq_iff A r hker n _ _).2 fun d hd => ?_
  rw [PowerSeries.coeff_trunc, if_pos hd, PowerSeries.coeff_mk]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  exact (hmono d k d (by omega)).symm

/-- `ℚ[[t]] ≅ lim A_n`. -/
def limitEquiv : PowerSeries ℚ ≃+*
    (limit (Functor.ofOpSequence f) : CommRingCat.{0}) :=
  RingEquiv.ofBijective (toLimit A f r hker hf).hom
    ⟨toLimit_injective A f r hker hf, toLimit_surjective A f r hker hsurj hf⟩

/-- The coordinate `lim A_n ≅ ℚ[[t]] ⊆ ℚ((t))`. -/
def towerCoordinate :
    (limit (Functor.ofOpSequence f) : CommRingCat.{0}) →+* LaurentSeries ℚ :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (limitEquiv A f r hker hsurj hf).symm.toRingHom

theorem towerCoordinate_limitEquiv (F : PowerSeries ℚ) :
    towerCoordinate A f r hker hsurj hf (limitEquiv A f r hker hsurj hf F) =
      HahnSeries.ofPowerSeries ℤ ℚ F := by
  simp [towerCoordinate]

theorem π_limitEquiv (n : ℕ) (F : PowerSeries ℚ) :
    limit.π (Functor.ofOpSequence f) (op n) (limitEquiv A f r hker hsurj hf F) =
      r n (PowerSeries.trunc (n + 1) F) :=
  π_toLimit A f r hker hf n F

/-- `ℚ[[t]] = {g ∈ ℚ((t)) | g has no negative coefficients}`. -/
theorem range_ofPowerSeries :
    Set.range (HahnSeries.ofPowerSeries ℤ ℚ) = LaurentSeries.orderGE ℚ 0 := by
  ext g
  constructor
  · rintro ⟨F, rfl⟩ m hm
    rw [PowerSeries.coeff_coe, if_pos hm]
  · intro hg
    refine ⟨PowerSeries.mk fun d => g.coeff d, HahnSeries.ext (funext fun m => ?_)⟩
    change ((PowerSeries.mk fun d => g.coeff d : PowerSeries ℚ) : LaurentSeries ℚ).coeff m = _
    rw [PowerSeries.coeff_coe]
    split_ifs with hm
    · exact (hg m hm).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hm)]

theorem towerCoordinate_injective : Function.Injective (towerCoordinate A f r hker hsurj hf) :=
  HahnSeries.ofPowerSeries_injective.comp (RingEquiv.injective _)

theorem towerCoordinate_range :
    Set.range (towerCoordinate A f r hker hsurj hf) = LaurentSeries.orderGE ℚ 0 := by
  rw [towerCoordinate, RingHom.coe_comp, Set.range_comp, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, (RingEquiv.surjective _).range_eq, Set.image_univ,
    range_ofPowerSeries]

include hker in
theorem isNilpotent_r_zero (p : ℚ[X]) : IsNilpotent (r 0 p) ↔ IsNilpotent (p.coeff 0) := by
  have h : ∀ m : ℕ, r 0 p ^ m = 0 ↔ p.coeff 0 ^ m = 0 := fun m => by
    rw [← map_pow, ← (r 0).map_zero, r_eq_iff A r hker 0]
    have key : (p ^ m).coeff 0 = p.coeff 0 ^ m := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, eval_pow]
    refine ⟨fun h => ?_, fun h d hd => ?_⟩
    · rw [← key]; simpa using h 0 (by omega)
    · rw [show d = 0 by omega, key, h, Polynomial.coeff_zero]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, (h m).1 hm⟩, fun ⟨m, hm⟩ => ⟨m, (h m).2 hm⟩⟩

theorem towerCoordinate_isNilpotent_iff (a : (limit (Functor.ofOpSequence f) : CommRingCat.{0})) :
    IsNilpotent (limit.π (Functor.ofOpSequence f) (op 0) a) ↔
      IsNilpotent ((towerCoordinate A f r hker hsurj hf a).coeff 0) := by
  obtain ⟨F, rfl⟩ := (limitEquiv A f r hker hsurj hf).surjective a
  rw [π_limitEquiv, towerCoordinate_limitEquiv, zero_add]
  have h := isNilpotent_r_zero A r hker (PowerSeries.trunc 1 F)
  rw [PowerSeries.coeff_trunc, if_pos one_pos] at h
  rw [PowerSeries.coeff_coe, if_neg (lt_irrefl 0)]
  exact h

theorem towerCoordinate_eq_algebraMap (c : ℚ)
    (a : (limit (Functor.ofOpSequence f) : CommRingCat.{0}))
    (h : towerCoordinate A f r hker hsurj hf a = algebraMap ℚ _ c) (n : ℕ) :
    limit.π (Functor.ofOpSequence f) (op n) a = r n (Polynomial.C c) := by
  obtain ⟨F, rfl⟩ := (limitEquiv A f r hker hsurj hf).surjective a
  rw [towerCoordinate_limitEquiv, HahnSeries.algebraMap_apply'] at h
  have hC : algebraMap ℚ (PowerSeries ℚ) c = PowerSeries.C c := rfl
  rw [π_limitEquiv, HahnSeries.ofPowerSeries_injective h, hC, PowerSeries.trunc_C]

end Tower

section AffineLine

/-- The structure map `𝔸¹_ℚ = Spec ℚ[t] → Spec ℚ`. -/
abbrev lineProj : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The rational point `x = 0` of `𝔸¹_ℚ` (`t ↦ 0`). -/
abbrev originPt : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

theorem originPt_comp :
    originPt ≫ lineProj = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _))

/-- `Spec ℚ → Spec ℚ`, the base change of `𝔸¹_ℚ` to `R = ℚ`. -/
abbrev baseChange : Spec (.of ℚ) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ))

instance : IsIso baseChange := by
  show IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)))
  rw [Algebra.algebraMap_self]
  exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))

/-- `X_ℚ = 𝔸¹_ℚ ×_ℚ Spec ℚ`. -/
abbrev lineBase : Scheme.{0} := Limits.pullback lineProj baseChange

instance : IsAffine lineBase := .of_isIso (pullback.fst lineProj baseChange)

/-- The graph `Γ_x : Spec ℚ → X_ℚ` of `x = 0`. -/
abbrev graph : Spec (.of ℚ) ⟶ lineBase := Scheme.pointGraph lineProj ℚ originPt originPt_comp

theorem graph_fst : graph ≫ pullback.fst lineProj baseChange = originPt := pullback.lift_fst _ _ _

/-- `ℚ[t] ≅ Γ(X_ℚ, O)`. -/
abbrev lineSections : CommRingCat.of ℚ[X] ⟶ Γ(lineBase, ⊤) :=
  (Scheme.ΓSpecIso (.of ℚ[X])).inv ≫ (pullback.fst lineProj baseChange).appTop

theorem lineSections_bijective : Function.Bijective lineSections.hom :=
  haveI : IsIso (pullback.fst lineProj baseChange).appTop :=
    inferInstanceAs (IsIso ((pullback.fst lineProj baseChange).app ⊤))
  (asIso lineSections).commRingCatIsoToRingEquiv.bijective

theorem lineSections_graph :
    lineSections ≫ graph.appTop =
      CommRingCat.ofHom (Polynomial.evalRingHom 0) ≫ (Scheme.ΓSpecIso (.of ℚ)).inv := by
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, graph_fst, Scheme.ΓSpecIso_inv_naturality]

theorem ker_graph_lineSections :
    RingHom.ker (graph.appTop.hom.comp lineSections.hom) = Ideal.span {X} := by
  have h := congrArg CommRingCat.Hom.hom lineSections_graph
  change RingHom.ker (lineSections ≫ graph.appTop).hom = _
  have hinj : Function.Injective (Scheme.ΓSpecIso (.of ℚ)).inv.hom :=
    (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.symm.injective
  rw [h, CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hinj,
    CommRingCat.hom_ofHom, Polynomial.ker_evalRingHom, map_zero, sub_zero]

/-- The ideal sheaf `Iⁿ⁺¹` of the `n`-th neighbourhood of `Γ_x`. -/
abbrev nbhdIdeal (n : ℕ) : lineBase.IdealSheafData := graph.ker ^ (n + 1)

theorem nbhdIdeal_le (n : ℕ) : nbhdIdeal (n + 1) ≤ nbhdIdeal n :=
  Scheme.IdealSheafData.le_def.2 fun U => by
    simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_pow_right (by omega)

/-- `Γ(X_ℚ, O) → Γ(V(Iⁿ⁺¹), O)`, precomposed with `ℚ[t] ≅ Γ(X_ℚ, O)`. -/
def nbhdRestrict (n : ℕ) :
    ℚ[X] →+* Scheme.graphNbhdRing lineProj ℚ originPt originPt_comp n :=
  (nbhdIdeal n).subschemeι.appTop.hom.comp lineSections.hom

/-- `X_ℚ` as an affine open of itself. -/
abbrev topAffine : lineBase.affineOpens := ⟨⊤, isAffineOpen_top lineBase⟩

theorem nbhdRestrict_surjective (n : ℕ) : Function.Surjective (nbhdRestrict n) :=
  ((nbhdIdeal n).subschemeι_app_surjective topAffine).comp lineSections_bijective.2

theorem ker_nbhdRestrict (n : ℕ) :
    RingHom.ker (nbhdRestrict n) = Ideal.span {X ^ (n + 1)} := by
  let e := RingEquiv.ofBijective lineSections.hom lineSections_bijective
  have hker : RingHom.ker ((nbhdIdeal n).subschemeι.appTop.hom) =
      RingHom.ker graph.appTop.hom ^ (n + 1) := by
    have h1 := (nbhdIdeal n).ker_subschemeι_app topAffine
    have h2 := graph.ker_apply topAffine
    simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at h1
    rw [h2] at h1
    exact h1
  change RingHom.ker (((nbhdIdeal n).subschemeι.appTop.hom).comp lineSections.hom :
    ℚ[X] →+* Γ((nbhdIdeal n).subscheme, ⊤)) = _
  rw [← RingHom.comap_ker, hker]
  change Ideal.comap e _ = _
  rw [← Ideal.map_symm, Ideal.map_pow, Ideal.map_symm,
    show Ideal.comap e (RingHom.ker graph.appTop.hom) =
      RingHom.ker (graph.appTop.hom.comp lineSections.hom) from Ideal.ext fun _ => Iff.rfl,
    ker_graph_lineSections, Ideal.span_singleton_pow]

theorem nbhdRestrict_compat (n : ℕ) (p : ℚ[X]) :
    (Scheme.IdealSheafData.inclusion (nbhdIdeal_le n)).appTop (nbhdRestrict (n + 1) p) =
      nbhdRestrict n p := by
  change ((nbhdIdeal (n + 1)).subschemeι.appTop ≫
      (Scheme.IdealSheafData.inclusion (nbhdIdeal_le n)).appTop) (lineSections p) =
    (nbhdIdeal n).subschemeι.appTop (lineSections p)
  rw [← Scheme.Hom.comp_appTop, Scheme.IdealSheafData.inclusion_subschemeι]

/-- The transition `Γ(V(Iⁿ⁺²), O) → Γ(V(Iⁿ⁺¹), O)`. -/
abbrev nbhdTransition (n : ℕ) :
    Scheme.graphNbhdRing lineProj ℚ originPt originPt_comp (n + 1) ⟶
      Scheme.graphNbhdRing lineProj ℚ originPt originPt_comp n :=
  (Scheme.IdealSheafData.inclusion (nbhdIdeal_le n)).appTop

/-- The formal coordinate `α : Ô_{Γ_x} ≅ ℚ[[t]] ⊆ ℚ((t))` of `𝔸¹_ℚ` at `x = 0`. -/
def lineCoordinate :
    Scheme.graphCompletion lineProj ℚ originPt originPt_comp →+* LaurentSeries ℚ :=
  towerCoordinate (Scheme.graphNbhdRing lineProj ℚ originPt originPt_comp) nbhdTransition
    nbhdRestrict ker_nbhdRestrict nbhdRestrict_surjective nbhdRestrict_compat

/-- Model: the formal coordinate `t` of the affine line `𝔸¹_ℚ = Spec ℚ[t]` at its rational point
`x = 0` (`R = ℚ`): the completion of `X_ℚ` along the graph of `x` is `lim ℚ[t]/(tⁿ⁺¹) = ℚ[[t]]`,
and `α` is its inclusion into `ℚ((t))`.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
theorem isFormalCoordinate_affineLine :
    Scheme.IsFormalCoordinate lineProj ℚ originPt originPt_comp lineCoordinate where
  injective := towerCoordinate_injective _ nbhdTransition nbhdRestrict ker_nbhdRestrict
    nbhdRestrict_surjective nbhdRestrict_compat
  range_eq := towerCoordinate_range _ nbhdTransition nbhdRestrict ker_nbhdRestrict
    nbhdRestrict_surjective nbhdRestrict_compat
  isNilpotent_iff a := towerCoordinate_isNilpotent_iff _ nbhdTransition nbhdRestrict
    ker_nbhdRestrict nbhdRestrict_surjective nbhdRestrict_compat a
  linear c a h n := (towerCoordinate_eq_algebraMap _ nbhdTransition nbhdRestrict
    ker_nbhdRestrict nbhdRestrict_surjective nbhdRestrict_compat c a h n).trans
      (congrArg (fun g : ℚ →+* _ => g c)
        (RingHom.ext_rat ((nbhdRestrict n).comp Polynomial.C)
          (Scheme.graphNbhdStructure lineProj ℚ originPt originPt_comp n).hom))

end AffineLine

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Parahoric
