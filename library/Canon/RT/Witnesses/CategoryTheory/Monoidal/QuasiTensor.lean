import Canon.CategoryTheory.Monoidal.QuasiTensor
import Canon.CategoryTheory.Monoidal.QuasiTensor.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep

universe u

open CategoryTheory MonoidalCategory Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

namespace RT.Witnesses.CategoryTheory.Monoidal.QuasiTensor

/-- `Vec_ℚ`, finite-dimensional rational vector spaces with `⊗_ℚ`, is a quasi-tensor category, its
associator witnessing `⊗ ∘ (⊗ × Id) ≅ ⊗ ∘ (Id × ⊗)` (ENO §8.4: every tensor category is one). -/
noncomputable def quasiTensorCategory_vecRat : QuasiTensorCategory (FGModuleCat.{0} ℚ) :=
  ⟨curriedTensor _, ⟨curriedAssociatorNatIso _⟩⟩

section Action

variable {V : Type*} [Category V] [MonoidalCategory V] [Preadditive V] [RightRigidCategory V]
  {G : Type*} [Group G] [HasBinaryBiproducts (Action V G)]

/-- The objects of `Action V G` on which every element of the subgroup `N` acts trivially
(`Rep(G/N) ⊆ Rep(G)` when `N` is normal). -/
def trivialOn (N : Subgroup G) : ObjectProperty (Action V G) :=
  fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

theorem trivialOn_isFusionSubcategory (N : Subgroup G) :
    (trivialOn (V := V) N).IsFusionSubcategory where
  unit_mem n _ := Action.tensorUnit_ρ
  tensor_mem {X Y} hX hY n hn := by
    rw [Action.tensor_ρ, hX n hn, hY n hn, id_tensorHom_id]
    rfl
  rightDual_mem {X} hX n hn := by
    rw [Action.rightDual_ρ, hX _ (N.inv_mem hn)]
    exact rightAdjointMate_id
  biprod_mem {X Y} hX hY n hn := by
    have hl := (biprod.inl : X ⟶ X ⊞ Y).comm n
    have hr := (biprod.inr : Y ⟶ X ⊞ Y).comm n
    rw [hX n hn, Category.id_comp] at hl
    rw [hY n hn, Category.id_comp] at hr
    have ht := congrArg Action.Hom.hom (biprod.total (X := X) (Y := Y))
    rw [Action.add_hom, Action.comp_hom, Action.comp_hom, Action.id_hom] at ht
    change (X ⊞ Y).ρ n = 𝟙 (X ⊞ Y).V
    rw [← Category.id_comp ((X ⊞ Y).ρ n), ← ht, Preadditive.add_comp, Category.assoc,
      Category.assoc, ← hl, ← hr, ht]
  retract_mem {X Y} i r hir hX n hn := by
    have hi := i.comm n
    have h := congrArg Action.Hom.hom hir
    rw [Action.comp_hom, Action.id_hom] at h
    change Y.ρ n = 𝟙 Y.V
    rw [← Category.comp_id (Y.ρ n), ← h, ← Category.assoc, hi, Category.assoc, hX n hn,
      Category.id_comp, h]

end Action

/-- In `Rep_ℚ(ℤ/2 × ℤ/2) = FDRep ℚ (ℤˣ × ℤˣ)`, the representations on which the first factor acts
trivially form a (proper, non-trivial) fusion subcategory, `Rep_ℚ(ℤ/2) ⊆ Rep_ℚ(ℤ/2 × ℤ/2)`. -/
theorem isFusionSubcategory_trivialOnFst :
    (trivialOn (MonoidHom.ker (MonoidHom.snd ℤˣ ℤˣ)) :
      ObjectProperty (FDRep.{0} ℚ (ℤˣ × ℤˣ))).IsFusionSubcategory :=
  trivialOn_isFusionSubcategory _

section Sign

/-- `Vec_ℚ` is rigid: right duals are the linear duals, left duals come from the symmetry. -/
@[instance_reducible]
noncomputable def fgModuleCatRigid : RigidCategory (FGModuleCat.{0} ℚ) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] fgModuleCatRigid

instance forget_reflectsIsomorphisms :
    (Action.forget (FGModuleCat.{0} ℚ) ℤˣ).ReflectsIsomorphisms :=
  ⟨fun f h => by
    have : IsIso f.hom := h
    exact Action.isIso_of_hom_isIso f⟩

/-- A linear map between finite-dimensional spaces, as a morphism of `Vec_ℚ`. -/
noncomputable abbrev linHom {X Y : FGModuleCat.{0} ℚ} (f : X →ₗ[ℚ] Y) : X ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

/-- The character `u ↦ u ^ n` of `ℤˣ`, with values in `ℚ`. -/
def chi (n : ℕ) (u : ℤˣ) : ℚ := ((u : ℤ) : ℚ) ^ n

lemma chi_mul (n : ℕ) (u v : ℤˣ) : chi n (u * v) = chi n u * chi n v := by
  simp [chi, mul_pow]

lemma chi_one (n : ℕ) : chi n 1 = 1 := by simp [chi]

lemma chi_add (m n : ℕ) (u : ℤˣ) : chi (m + n) u = chi m u * chi n u := by
  simp [chi, pow_add]

lemma chi_two (u : ℤˣ) : chi 2 u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [chi]

/-- The action `u ↦ u ^ n` of `ℤˣ` on the line `ℚ`. -/
noncomputable def lineρ (n : ℕ) : ℤˣ →* End (𝟙_ (FGModuleCat.{0} ℚ)) where
  toFun u := chi n u • 𝟙 _
  map_one' := by rw [chi_one, one_smul]; rfl
  map_mul' u v := by
    rw [End.mul_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, chi_mul,
      mul_comm]

/-- The one-dimensional representation `u ↦ u ^ n` of `ℤˣ ≅ ℤ/2` on `ℚ`: the trivial
representation for `n` even, the sign representation for `n` odd. -/
noncomputable def line (n : ℕ) : FDRep.{0} ℚ ℤˣ := Action.mk (𝟙_ (FGModuleCat.{0} ℚ)) (lineρ n)

lemma line_ρ (n : ℕ) (u : ℤˣ) : Action.ρ (line n) u = chi n u • 𝟙 _ := rfl

/-- `line n ⊗ line 1 ≅ line (n + 1)`. -/
noncomputable def lineTensor (n : ℕ) : line n ⊗ line 1 ≅ line (n + 1) :=
  Action.mkIso (λ_ (𝟙_ (FGModuleCat.{0} ℚ))) fun u => by
    rw [Action.tensor_ρ, line_ρ, line_ρ, line_ρ, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Linear.smul_comp, Category.id_comp, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Linear.smul_comp, Linear.smul_comp, smul_smul, ← chi_add, Linear.comp_smul]
    exact congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- `line 0` is the tensor unit (the trivial representation). -/
noncomputable def lineZero : line 0 ≅ 𝟙_ (FDRep.{0} ℚ ℤˣ) :=
  Action.mkIso (Iso.refl _) fun u => by
    rw [line_ρ, Action.tensorUnit_ρ]
    simp [chi]
    rfl

/-- `line m ≅ line n` when the two characters agree. -/
noncomputable def lineCongr {m n : ℕ} (h : ∀ u, chi m u = chi n u) : line m ≅ line n :=
  Action.mkIso (Iso.refl _) fun u => by rw [line_ρ, line_ρ, h u]; rfl

lemma tpowR_line (n : ℕ) : Nonempty (tpowR (line 1) n ≅ line n) := by
  induction n with
  | zero => exact ⟨lineZero.symm⟩
  | succ n ih => exact ⟨whiskerRightIso ih.some (line 1) ≪≫ lineTensor n⟩

/-- The line `ℚ` (the tensor unit) is a simple object of `Vec_ℚ`. -/
theorem simple_unit : Simple (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have : Simple ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj (𝟙_ _)) :=
    show Simple (ModuleCat.of ℚ ℚ) from inferInstance
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) _

theorem simple_line (n : ℕ) : Simple (line n) := by
  have : Simple ((Action.forget (FGModuleCat.{0} ℚ) ℤˣ).obj (line n)) := simple_unit
  exact Functor.simple_of_simple_obj (Action.forget (FGModuleCat.{0} ℚ) ℤˣ) _

end Sign

section Decomposition

attribute [local instance] fgModuleCatRigid

lemma vec_hom_ext {X Y : FGModuleCat.{0} ℚ} {f g : X ⟶ Y} (h : ∀ x : X, f.hom.hom x = g.hom.hom x) :
    f = g := by
  ext x
  exact h x

variable (V : FDRep.{0} ℚ ℤˣ)

/-- The action of the generator `-1` of `ℤˣ`. -/
noncomputable abbrev sgn : V →ₗ[ℚ] V := FDRep.ρ V (-1)

lemma sgn_sgn (v : V) : sgn V (sgn V v) = v := by
  have h := (FDRep.ρ V).map_mul (-1) (-1)
  rw [show ((-1 : ℤˣ) * -1) = 1 by decide, map_one] at h
  exact (LinearMap.congr_fun h v).symm

lemma rho_apply {n : ℕ} (u : ℤˣ) {v : V} (h : sgn V v = (-1 : ℚ) ^ n • v) :
    FDRep.ρ V u v = chi n u • v := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [chi]
  · simpa [chi] using h

/-- The map `line n → V`, `1 ↦ e`, for `e` of weight `n`. -/
noncomputable def lineTo {n : ℕ} (e : V) (he : sgn V e = (-1 : ℚ) ^ n • e) : line n ⟶ V where
  hom := linHom (LinearMap.toSpanSingleton ℚ V e)
  comm u := vec_hom_ext fun (x : ℚ) => by
    change (chi n u • x) • e = FDRep.ρ V u (x • e)
    rw [map_smul, rho_apply V u he, smul_smul, smul_eq_mul, mul_comm]

/-- The map `V → line n` given by a functional `c` of weight `n`. -/
noncomputable def lineFrom {n : ℕ} (c : V →ₗ[ℚ] ℚ)
    (hc : ∀ v, c (sgn V v) = (-1 : ℚ) ^ n * c v) : V ⟶ line n where
  hom := linHom (X := V.V) (Y := (line n).V) c
  comm u := vec_hom_ext fun v => by
    change c (FDRep.ρ V u v) = chi n u • c v
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [chi]
    · rw [hc]
      simp [chi]

/-- The bicone exhibiting `V` as a biproduct of lines, from an eigenbasis `e` of `-1` with dual
functionals `c`. -/
noncomputable def eigenBicone {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (e : J → V)
    (c : J → V →ₗ[ℚ] ℚ) (he : ∀ j, sgn V (e j) = (-1 : ℚ) ^ w j • e j)
    (hc : ∀ j v, c j (sgn V v) = (-1 : ℚ) ^ w j * c j v)
    (hce : ∀ i j, c i (e j) = if j = i then 1 else 0) : Bicone (fun j => line (w j)) where
  pt := V
  π j := lineFrom V (c j) (hc j)
  ι j := lineTo V (e j) (he j)
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      apply Action.Hom.ext
      refine vec_hom_ext fun (x : ℚ) => ?_
      change c i (x • e i) = x
      rw [map_smul, hce, if_pos rfl, smul_eq_mul, mul_one]
    · apply Action.Hom.ext
      refine vec_hom_ext fun (x : ℚ) => ?_
      change c j (x • e i) = (0 : ℚ)
      rw [map_smul, hce, if_neg h, smul_zero]

lemma eigenBicone_isBilimit {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (e : J → V)
    (c : J → V →ₗ[ℚ] ℚ) (he : ∀ j, sgn V (e j) = (-1 : ℚ) ^ w j • e j)
    (hc : ∀ j v, c j (sgn V v) = (-1 : ℚ) ^ w j * c j v)
    (hce : ∀ i j, c i (e j) = if j = i then 1 else 0) (htot : ∀ v, ∑ j, c j v • e j = v) :
    Nonempty (eigenBicone V w e c he hc hce).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    apply (Action.forget _ _ ⋙ forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    ext v
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact htot v)⟩

/-- The `+1`-eigenspace of `-1`. -/
noncomputable def V0 : Submodule ℚ V := LinearMap.ker (sgn V - LinearMap.id)

/-- The `-1`-eigenspace of `-1`. -/
noncomputable def V1 : Submodule ℚ V := LinearMap.ker (sgn V + LinearMap.id)

lemma mem_V0 {v : V} : v ∈ V0 V ↔ sgn V v = v := by
  simp [V0, sub_eq_zero]

lemma mem_V1 {v : V} : v ∈ V1 V ↔ sgn V v = -v := by
  simp [V1, add_eq_zero_iff_eq_neg]

/-- The projection onto the `+1`-eigenspace. -/
noncomputable def P0 : V →ₗ[ℚ] V0 V :=
  LinearMap.codRestrict _ ((2⁻¹ : ℚ) • (LinearMap.id + sgn V)) fun v => by
    rw [mem_V0]
    simp [sgn_sgn, add_comm]

/-- The projection onto the `-1`-eigenspace. -/
noncomputable def P1 : V →ₗ[ℚ] V1 V :=
  LinearMap.codRestrict _ ((2⁻¹ : ℚ) • (LinearMap.id - sgn V)) fun v => by
    rw [mem_V1]
    simp [sgn_sgn, smul_sub]

lemma P0_coe (v : V) : (P0 V v : V) = (2⁻¹ : ℚ) • (v + sgn V v) := rfl

lemma P1_coe (v : V) : (P1 V v : V) = (2⁻¹ : ℚ) • (v - sgn V v) := rfl

lemma P0_sgn (v : V) : P0 V (sgn V v) = P0 V v :=
  Subtype.ext (by rw [P0_coe, P0_coe, sgn_sgn, add_comm])

lemma P1_sgn (v : V) : P1 V (sgn V v) = -P1 V v :=
  Subtype.ext (by rw [Submodule.coe_neg, P1_coe, P1_coe, sgn_sgn, ← smul_neg, neg_sub])

lemma half_add_half (v : V) : (2⁻¹ : ℚ) • (v + v) = v := by
  rw [← two_smul ℚ v, smul_smul]
  norm_num

lemma P0_V0 (x : V0 V) : P0 V x = x :=
  Subtype.ext (by rw [P0_coe, (mem_V0 V).1 x.2, half_add_half])

lemma P1_V0 (x : V0 V) : P1 V x = 0 :=
  Subtype.ext (by rw [P1_coe, (mem_V0 V).1 x.2, sub_self, smul_zero]; rfl)

lemma P0_V1 (x : V1 V) : P0 V x = 0 :=
  Subtype.ext (by rw [P0_coe, (mem_V1 V).1 x.2, add_neg_cancel, smul_zero]; rfl)

lemma P1_V1 (x : V1 V) : P1 V x = x :=
  Subtype.ext (by rw [P1_coe, (mem_V1 V).1 x.2, sub_neg_eq_add, half_add_half])

lemma P0_add_P1 (v : V) : (P0 V v : V) + P1 V v = v := by
  rw [P0_coe, P1_coe, ← smul_add, add_add_sub_cancel, half_add_half]

/-- Every finite-dimensional rational representation of `ℤ/2` is a finite biproduct of the two
lines `line 0` (trivial) and `line 1` (sign). -/
theorem exists_iso_biproduct_line :
    ∃ (n : ℕ) (S : Fin n → FDRep.{0} ℚ ℤˣ), (∀ i, Simple (S i)) ∧ Nonempty (V ≅ ⨁ S) := by
  let b0 := Module.finBasis ℚ (V0 V)
  let b1 := Module.finBasis ℚ (V1 V)
  let w : Fin (finrank ℚ (V0 V)) ⊕ Fin (finrank ℚ (V1 V)) → ℕ := Sum.elim (fun _ => 0) fun _ => 1
  let e : Fin (finrank ℚ (V0 V)) ⊕ Fin (finrank ℚ (V1 V)) → V :=
    Sum.elim (fun i => (b0 i : V)) fun i => (b1 i : V)
  let c : Fin (finrank ℚ (V0 V)) ⊕ Fin (finrank ℚ (V1 V)) → V →ₗ[ℚ] ℚ :=
    Sum.elim (fun i => b0.coord i ∘ₗ P0 V) fun i => b1.coord i ∘ₗ P1 V
  have he : ∀ j, sgn V (e j) = (-1 : ℚ) ^ w j • e j := by
    rintro (i | i)
    · simpa [e, w] using (mem_V0 V).1 (b0 i).2
    · simpa [e, w] using (mem_V1 V).1 (b1 i).2
  have hc : ∀ j v, c j (sgn V v) = (-1 : ℚ) ^ w j * c j v := by
    rintro (i | i) v
    · simp [c, w, P0_sgn]
    · simp [c, w, P1_sgn]
  have hce : ∀ i j, c i (e j) = if j = i then 1 else 0 := by
    rintro (i | i) (j | j)
    · simp [c, e, P0_V0, Finsupp.single_apply]
    · simp [c, e, P0_V1]
    · simp [c, e, P1_V0]
    · simp [c, e, P1_V1, Finsupp.single_apply]
  have htot : ∀ v, ∑ j, c j v • e j = v := by
    intro v
    rw [Fintype.sum_sum_type]
    have h0 := congrArg Subtype.val (b0.sum_repr (P0 V v))
    have h1 := congrArg Subtype.val (b1.sum_repr (P1 V v))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h0 h1
    simp only [c, e, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_comp, Function.comp_apply,
      Basis.coord_apply]
    rw [h0, h1, P0_add_P1]
  obtain ⟨hb⟩ := eigenBicone_isBilimit V w e c he hc hce htot
  refine ⟨_, _, fun i => simple_line (w (finSumFinEquiv.symm i)), ⟨?_⟩⟩
  exact biproduct.uniqueUpToIso _
    (((eigenBicone V w e c he hc hce).whiskerIsBilimitIff finSumFinEquiv.symm).2 hb)

end Decomposition

section Simple

attribute [local instance] fgModuleCatRigid

/-- A non-zero vector `e` of weight `n` gives a monomorphism `line n ⟶ V`; when `V` is simple
it is an isomorphism. -/
lemma iso_line_of_simple (V : FDRep.{0} ℚ ℤˣ) [Simple V] {n : ℕ} (e : V)
    (he : sgn V e = (-1 : ℚ) ^ n • e) (he0 : e ≠ 0) : Nonempty (V ≅ line n) := by
  let f := lineTo V e he
  have : Mono f :=
    (Action.forget _ _ ⋙ forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).mono_of_mono_map (by
      rw [ModuleCat.mono_iff_injective]
      exact smul_left_injective ℚ he0)
  have : IsIso f := isIso_of_mono_of_nonzero fun h => he0 (by
    have h1 := congrArg (fun g : line n ⟶ V => g.hom.hom.hom (1 : ℚ)) h
    exact (one_smul ℚ e).symm.trans (h1.trans rfl))
  exact ⟨(asIso f).symm⟩

/-- Every simple object of `Rep_ℚ(ℤ/2)` is the trivial or the sign line. -/
theorem simple_iso_line (V : FDRep.{0} ℚ ℤˣ) [Simple V] : ∃ m < 2, Nonempty (V ≅ line m) := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! H
    refine id_nonzero V (Action.Hom.ext (vec_hom_ext fun x => ?_))
    rw [H x]
    exact (map_zero _).symm
  by_cases h0 : (P0 V v : V) = 0
  · have h1 : (P1 V v : V) ≠ 0 := fun h1 => hv (by rw [← P0_add_P1 V v, h0, h1, add_zero])
    exact ⟨1, by norm_num, iso_line_of_simple V _ (by simpa using (mem_V1 V).1 (P1 V v).2) h1⟩
  · exact ⟨0, by norm_num, iso_line_of_simple V _ (by simpa using (mem_V0 V).1 (P0 V v).2) h0⟩

/-- `End(𝟙) = ℚ` in `Rep_ℚ(ℤ/2)`. -/
lemma finrank_end_unit : Module.finrank ℚ (𝟙_ (FDRep.{0} ℚ ℤˣ) ⟶ 𝟙_ (FDRep.{0} ℚ ℤˣ)) = 1 := by
  let e : (𝟙_ (FDRep.{0} ℚ ℤˣ) ⟶ 𝟙_ (FDRep.{0} ℚ ℤˣ)) ≃ₗ[ℚ]
      (𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) :=
    { toFun f := f.hom
      invFun g := ⟨g, fun u => by
        rw [Action.tensorUnit_ρ]
        exact (Category.id_comp g).trans (Category.comp_id g).symm⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  let e2 : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) ≃ₗ[ℚ] (ℚ →ₗ[ℚ] ℚ) :=
    InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
  rw [e.finrank_eq, e2.finrank_eq, Module.finrank_linearMap_self]
  exact finrank_self ℚ

/-- `Rep_ℚ(ℤ/2)`, finite-dimensional rational representations of `ℤˣ ≅ ℤ/2`, is a fusion
category (Maschke): every object is a sum of the trivial and the sign line, `End(𝟙) = ℚ`. -/
theorem isFusionCategory_rep : IsFusionCategory ℚ (FDRep.{0} ℚ ℤˣ) where
  finiteDimensional_hom X Y := inferInstance
  exists_iso_biproduct_simple := exists_iso_biproduct_line
  exists_simple_representatives := by
    refine ⟨2, fun i => line i, fun X hX => ?_⟩
    obtain ⟨m, hm, hX⟩ := simple_iso_line X
    exact ⟨⟨m, hm⟩, hX⟩
  finrank_end_tensorUnit := finrank_end_unit

/-- The sign line is not the unit. -/
lemma isEmpty_line_one_iso : IsEmpty (line 1 ≅ 𝟙_ (FDRep.{0} ℚ ℤˣ)) := by
  refine ⟨fun e => ?_⟩
  have h := e.hom.comm (-1)
  rw [line_ρ, Action.tensorUnit_ρ, Linear.smul_comp, Category.id_comp] at h
  replace h := h.trans (Category.comp_id _)
  have h2 : (2 : ℚ) • e.hom.hom = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    simp [chi]
  have hz : e.hom = 0 := Action.Hom.ext ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have := simple_line 1
  exact id_nonzero (line 1) (by rw [← e.hom_inv_id, hz, zero_comp])

/-- `Rep_ℚ(ℤ/2) ≃ Vec_{ℤ/2}` is a simple fusion category (ENO, after Definition 9.10: a pointed
fusion category is simple iff it is `Vec_{G,ω}` with `G` cyclic of prime order): its simple
objects are the powers of the sign line `X`, `X ⊗ X ≅ 𝟙`, and `X ≇ 𝟙`. -/
theorem isSimpleFusionCategory_rep : IsSimpleFusionCategory ℚ (FDRep.{0} ℚ ℤˣ) :=
  haveI := isFusionCategory_rep
  IsSimpleFusionCategory.of_pointed_prime Nat.prime_two (line 1) (simple_line 1)
    isEmpty_line_one_iso
    ⟨(tpowR_line 2).some ≪≫ lineCongr (n := 0) (fun u => by rw [chi_two]; simp [chi]) ≪≫
      lineZero⟩
    fun Y _ => by
      obtain ⟨m, -, ⟨h⟩⟩ := simple_iso_line Y
      exact ⟨m, ⟨h ≪≫ (tpowR_line m).some.symm⟩⟩

end Simple

section Products

open MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  CategoryTheory.RelativeTensor

/-- The images of Tambara's generators under `(m, n) ↦ m ⊗ n`. -/
noncomputable def genMap : ∀ {X Y : Obj (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    (FGModuleCat.{0} ℚ)}, Gen X Y → (X.fst ⊗ X.snd ⟶ Y.fst ⊗ Y.snd)
  | _, _, .pair f g => f ⊗ₘ g
  | _, _, .ι m a n => (α_ m a n).hom
  | _, _, .ιInv m a n => (α_ m a n).inv

/-- The prefunctor `(m, n) ↦ m ⊗ n` on Tambara's generator quiver. -/
noncomputable def genPrefunctor :
    Obj (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) ⥤q FGModuleCat.{0} ℚ where
  obj X := X.fst ⊗ X.snd
  map e := genMap e

/-- `(m, n) ↦ m ⊗ n` on paths. -/
noncomputable abbrev pathsL :
    Paths (Obj (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)) ⥤ FGModuleCat.{0} ℚ :=
  Paths.lift genPrefunctor

/-- Tambara's generator quiver for `Vec_ℚ` acting on itself. -/
abbrev Ob := Obj (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)

/-- The free `ℚ`-linear path category of `Ob`. -/
abbrev PreV := Pre ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)

/-- Paths between two objects of `PreV`. -/
abbrev PH (X Y : Paths Ob) : Type 1 := X ⟶ Y

/-- A morphism of `PreV` as a finitely supported function on paths. -/
def toFinsupp {X Y : PreV} (f : X ⟶ Y) : PH X Y →₀ ℚ := f

/-- A finitely supported function on paths as a morphism of `PreV`. -/
def ofFinsupp {X Y : PreV} (f : PH X Y →₀ ℚ) : X ⟶ Y := f

/-- `(m, n) ↦ m ⊗ n` on morphisms of `PreV`. -/
noncomputable def preMap {X Y : PreV} (f : PH X Y →₀ ℚ) :
    pathsL.obj X ⟶ pathsL.obj Y :=
  f.sum fun p r => r • pathsL.map p

lemma preMap_add {X Y : PreV} (f g : PH X Y →₀ ℚ) :
    preMap (f + g) = preMap f + preMap g :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℚ _) fun _ _ _ => add_smul _ _ _

lemma preMap_single {X Y : PreV} (p : PH X Y) (r : ℚ) :
    preMap (Finsupp.single p r) = r • pathsL.map p :=
  Finsupp.sum_single_index (zero_smul ℚ _)

lemma ofFinsupp_add {X Y : PreV} (f g : PH X Y →₀ ℚ) :
    ofFinsupp (f + g) = ofFinsupp f + ofFinsupp g := rfl

lemma ofFinsupp_single_comp {X Y Z : PreV} (p : PH X Y)
    (q : PH Y Z) (r s : ℚ) :
    ofFinsupp (Finsupp.single p r) ≫ ofFinsupp (Finsupp.single q s) =
      ofFinsupp (Finsupp.single (p ≫ q) (r * s)) :=
  Free.single_comp_single ℚ _ p q r s

lemma preMap_comp {X Y Z : PreV} (f : PH X Y →₀ ℚ)
    (g : PH Y Z →₀ ℚ) :
    preMap (toFinsupp (ofFinsupp f ≫ ofFinsupp g)) = preMap f ≫ preMap g := by
  induction f using Finsupp.induction_linear with
  | zero =>
    change preMap (toFinsupp ((0 : X ⟶ Y) ≫ ofFinsupp g)) = _
    rw [Limits.zero_comp]
    change preMap 0 = preMap 0 ≫ _
    simp [preMap]
  | add f₁ f₂ w₁ w₂ =>
    rw [ofFinsupp_add, Preadditive.add_comp]
    change preMap (toFinsupp _ + toFinsupp _) = _
    rw [preMap_add, preMap_add, w₁, w₂, Preadditive.add_comp]
  | single p r =>
    induction g using Finsupp.induction_linear with
    | zero =>
      change preMap (toFinsupp (_ ≫ (0 : Y ⟶ Z))) = _
      rw [Limits.comp_zero]
      change preMap 0 = _ ≫ preMap 0
      simp [preMap]
    | add g₁ g₂ w₁ w₂ =>
      rw [ofFinsupp_add, Preadditive.comp_add]
      change preMap (toFinsupp _ + toFinsupp _) = _
      rw [preMap_add, preMap_add, w₁, w₂, Preadditive.comp_add]
    | single q s =>
      rw [ofFinsupp_single_comp]
      change preMap (Finsupp.single _ _) = _
      rw [preMap_single, preMap_single, preMap_single]
      refine (congrArg (fun t => (r * s) • t) (pathsL.map_comp p q)).trans ?_
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- `(m, n) ↦ m ⊗ n` on the free `ℚ`-linear category of paths. -/
noncomputable def preL : PreV ⥤ FGModuleCat.{0} ℚ where
  obj X := pathsL.obj X
  map f := preMap (toFinsupp f)
  map_id X := by
    change preMap (Finsupp.single (𝟙 _) 1) = _
    rw [preMap_single, one_smul]
    exact pathsL.map_id _
  map_comp f g := preMap_comp (toFinsupp f) (toFinsupp g)

lemma preL_map_add {X Y : PreV} (f g : X ⟶ Y) : preL.map (f + g) = preL.map f + preL.map g :=
  preMap_add (toFinsupp f) (toFinsupp g)

lemma preMap_smul {X Y : PreV} (c : ℚ) (f : PH X Y →₀ ℚ) : preMap (c • f) = c • preMap f := by
  exact (Finsupp.sum_smul_index (h := fun p r => r • pathsL.map p) fun _ => zero_smul ℚ _).trans
    ((Finset.sum_congr rfl fun _ _ => mul_smul _ _ _).trans Finset.smul_sum.symm)

lemma preL_map_smul {X Y : PreV} (c : ℚ) (f : X ⟶ Y) : preL.map (c • f) = c • preL.map f :=
  preMap_smul c (toFinsupp f)

lemma preL_gen {X Y : Ob} (e : Gen X Y) : preL.map (gen (k := ℚ) e) = genMap e := by
  exact (preMap_single _ 1).trans ((one_smul ℚ _).trans (Paths.lift_toPath _ _))

lemma preL_rel {X Y : PreV} {f g : X ⟶ Y}
    (h : Rel ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) f g) :
    preL.map f = preL.map g := by
  cases h with
  | add_left f f' g =>
    rw [preL_map_add, preL_gen, preL_gen, preL_gen]
    exact MonoidalPreadditive.add_tensor f f' g
  | add_right f g g' =>
    rw [preL_map_add, preL_gen, preL_gen, preL_gen]
    exact MonoidalPreadditive.tensor_add f g g'
  | smul_left c f g =>
    rw [preL_map_smul, preL_gen, preL_gen]
    change (c • f) ⊗ₘ g = c • (f ⊗ₘ g)
    rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  | smul_right c f g =>
    rw [preL_map_smul, preL_gen, preL_gen]
    change f ⊗ₘ (c • g) = c • (f ⊗ₘ g)
    rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  | comp f f' g g' =>
    rw [Functor.map_comp, preL_gen, preL_gen, preL_gen]
    exact (tensorHom_comp_tensorHom f g f' g').symm
  | id m n =>
    rw [CategoryTheory.Functor.map_id, preL_gen]
    exact id_tensorHom_id m n
  | ι_ιInv m a n =>
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, preL_gen, preL_gen]
    exact (α_ m a n).hom_inv_id
  | ιInv_ι m a n =>
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, preL_gen, preL_gen]
    exact (α_ m a n).inv_hom_id
  | naturality f u g =>
    rw [Functor.map_comp, Functor.map_comp, preL_gen, preL_gen, preL_gen, preL_gen]
    exact associator_naturality f u g
  | pentagon m a a' n =>
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, preL_gen, preL_gen, preL_gen,
      preL_gen, preL_gen]
    change (α_ m (a ⊗ a') n).hom ≫ (𝟙 m ⊗ₘ (α_ a a' n).hom) =
      ((α_ m a a').inv ⊗ₘ 𝟙 n) ≫ (α_ (m ⊗ a) a' n).hom ≫ (α_ m a (a' ⊗ n)).hom
    monoidal
  | triangle m n =>
    rw [Functor.map_comp, preL_gen, preL_gen, preL_gen]
    change (α_ m (𝟙_ _) n).hom ≫ (𝟙 m ⊗ₘ (λ_ n).hom) = (ρ_ m).hom ⊗ₘ 𝟙 n
    monoidal

lemma preL_congr {X Y : PreV} {f g : X ⟶ Y}
    (h : Congr ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) f g) :
    preL.map f = preL.map g := by
  induction h with
  | of h => exact preL_rel h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_left h _ ih => rw [Functor.map_comp, Functor.map_comp, ih]
  | comp_right h _ ih => rw [Functor.map_comp, Functor.map_comp, ih]
  | add _ _ ih₁ ih₂ => rw [preL_map_add, preL_map_add, ih₁, ih₂]
  | smul c _ ih => rw [preL_map_smul, preL_map_smul, ih]

/-- The comparison functor `Vec ⊠_Vec Vec → Vec`, `(m, n) ↦ m ⊗ n`, out of Tambara's category. -/
noncomputable def tambaraL :
    RelativeTensor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) ⥤
      FGModuleCat.{0} ℚ :=
  CategoryTheory.Quotient.lift _ preL fun _ _ _ _ h => preL_congr h

/-- Tambara's category `Vec ⊠_Vec Vec` for `Vec_ℚ` acting on itself. -/
abbrev RTV := RelativeTensor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)

/-- The quotient functor onto `RTV`. -/
noncomputable abbrev qV : PreV ⥤ RTV :=
  RelativeTensor.quotient ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)

lemma relQ {X Y : PreV} {f g : X ⟶ Y}
    (h : Rel ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) f g) :
    qV.map f = qV.map g :=
  CategoryTheory.Quotient.sound _ (Congr.of h)

lemma tambaraL_map_q {X Y : PreV} (f : X ⟶ Y) : tambaraL.map (qV.map f) = preL.map f := rfl

lemma tambaraL_q_add {X Y : PreV} (f g : X ⟶ Y) :
    tambaraL.map (qV.map f + qV.map g) = tambaraL.map (qV.map f) + tambaraL.map (qV.map g) := by
  rw [← Functor.map_add]
  exact preL_map_add f g

lemma tambaraL_q_smul {X Y : PreV} (c : ℚ) (f : X ⟶ Y) :
    tambaraL.map (c • qV.map f) = c • tambaraL.map (qV.map f) := by
  rw [← Functor.map_smul]
  exact preL_map_smul c f

instance : tambaraL.Additive := ⟨fun {_ _} f g => by
  obtain ⟨f', rfl⟩ := (CategoryTheory.Quotient.full_functor _).map_surjective f
  obtain ⟨g', rfl⟩ := (CategoryTheory.Quotient.full_functor _).map_surjective g
  exact tambaraL_q_add f' g'⟩

instance : tambaraL.Linear ℚ := ⟨fun {_ _} f c => by
  obtain ⟨f', rfl⟩ := (CategoryTheory.Quotient.full_functor _).map_surjective f
  exact tambaraL_q_smul c f'⟩

/-- The object `(m, n)` of `RTV`. -/
noncomputable abbrev ptV (m n : FGModuleCat.{0} ℚ) : RTV := qV.obj (pt ℚ _ _ _ m n)

/-- The inverse `X ↦ (𝟙, X)` of `tambaraL`. -/
noncomputable abbrev tambaraK : FGModuleCat.{0} ℚ ⥤ RTV :=
  (projFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj (𝟙_ _)

instance : tambaraK.Additive :=
  (proj ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).additive_obj _

instance : tambaraK.Linear ℚ :=
  (proj ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).linear_obj _

lemma tambaraL_genQ {X Y : Ob} (e : Gen X Y) : tambaraL.map (genQ (k := ℚ) e) = genMap e :=
  preL_gen e

@[reassoc]
lemma pairQ_comp {m m' m'' n n' n'' : FGModuleCat.{0} ℚ} (f : m ⟶ m') (f' : m' ⟶ m'')
    (g : n ⟶ n') (g' : n' ⟶ n'') :
    genQ (k := ℚ) (A := FGModuleCat.{0} ℚ) (.pair f g) ≫ genQ (.pair f' g') =
      genQ (.pair (f ≫ f') (g ≫ g')) :=
  ((Functor.map_comp _ _ _).symm.trans (relQ (Rel.comp f f' g g')).symm)

lemma pairQ_id (m n : FGModuleCat.{0} ℚ) :
    genQ (k := ℚ) (A := FGModuleCat.{0} ℚ) (.pair (𝟙 m) (𝟙 n)) = 𝟙 _ :=
  (relQ (Rel.id m n)).trans (CategoryTheory.Functor.map_id _ _)

@[reassoc]
lemma ιQ_ιInvQ (m a n : FGModuleCat.{0} ℚ) :
    genQ (k := ℚ) (.ι m a n) ≫ genQ (.ιInv m a n) = 𝟙 _ :=
  (Functor.map_comp _ _ _).symm.trans
    ((relQ (Rel.ι_ιInv m a n)).trans (CategoryTheory.Functor.map_id _ _))

@[reassoc]
lemma ιInvQ_ιQ (m a n : FGModuleCat.{0} ℚ) :
    genQ (k := ℚ) (.ιInv m a n) ≫ genQ (.ι m a n) = 𝟙 _ :=
  (Functor.map_comp _ _ _).symm.trans
    ((relQ (Rel.ιInv_ι m a n)).trans (CategoryTheory.Functor.map_id _ _))

@[reassoc]
lemma natQ {m m' a a' n n' : FGModuleCat.{0} ℚ} (f : m ⟶ m') (u : a ⟶ a') (g : n ⟶ n') :
    genQ (k := ℚ) (.pair (f ⊙ᵣₘ u) g) ≫ genQ (.ι m' a' n') =
      genQ (.ι m a n) ≫ genQ (.pair f (u ⊙ₗₘ g)) :=
  (Functor.map_comp _ _ _).symm.trans
    ((relQ (Rel.naturality f u g)).trans (Functor.map_comp _ _ _))

lemma pentQ (m a a' n : FGModuleCat.{0} ℚ) :
    genQ (k := ℚ) (.ι m (a ⊗ a') n) ≫ genQ (.pair (𝟙 m) (αₗ a a' n).hom) =
      genQ (.pair (αᵣ m a a').hom (𝟙 n)) ≫ genQ (.ι (m ⊙ᵣ a) a' n) ≫
        genQ (.ι m a (a' ⊙ₗ n)) := by
  refine (Functor.map_comp _ _ _).symm.trans ((relQ (Rel.pentagon m a a' n)).trans ?_)
  rw [Functor.map_comp, Functor.map_comp]

/-- The pair `(m, n)` underlying an object of `RTV`. -/
def obV (X : RTV) : Ob :=
  CategoryTheory.Quotient.as (C := PreV) (r := Congr ℚ _ _ _) X

/-- `(m, n) → (𝟙 ⊗ m, n) → (𝟙, m ⊗ n)`. -/
noncomputable def etaH (m n : FGModuleCat.{0} ℚ) : ptV m n ⟶ ptV (𝟙_ _) (m ⊙ₗ n) :=
  genQ (.pair (λ_ m).inv (𝟙 n)) ≫ genQ (.ι (𝟙_ _) m n)

/-- `(𝟙, m ⊗ n) → (𝟙 ⊗ m, n) → (m, n)`. -/
noncomputable def etaI (m n : FGModuleCat.{0} ℚ) : ptV (𝟙_ _) (m ⊙ₗ n) ⟶ ptV m n :=
  genQ (.ιInv (𝟙_ _) m n) ≫ genQ (.pair (λ_ m).hom (𝟙 n))

lemma etaH_etaI (m n : FGModuleCat.{0} ℚ) : etaH m n ≫ etaI m n = 𝟙 _ := by
  rw [etaH, etaI, Category.assoc, ιQ_ιInvQ_assoc, pairQ_comp, Iso.inv_hom_id, Category.comp_id,
    pairQ_id]

lemma etaI_etaH (m n : FGModuleCat.{0} ℚ) : etaI m n ≫ etaH m n = 𝟙 _ := by
  rw [etaH, etaI, Category.assoc, pairQ_comp_assoc, Iso.hom_inv_id, Category.comp_id, pairQ_id,
    Category.id_comp, ιInvQ_ιQ]

/-- `(m, n) ≅ (𝟙 ⊗ m, n) ≅ (𝟙, m ⊗ n)`. -/
noncomputable def etaV (X : RTV) : X ≅ tambaraK.obj (tambaraL.obj X) where
  hom := etaH (obV X).fst (obV X).snd
  inv := etaI (obV X).fst (obV X).snd
  hom_inv_id := etaH_etaI _ _
  inv_hom_id := etaI_etaH _ _

lemma etaH_nat_pair {m n m' n' : FGModuleCat.{0} ℚ} (f : m ⟶ m') (g : n ⟶ n') :
    genQ (k := ℚ) (A := FGModuleCat.{0} ℚ) (.pair f g) ≫ etaH m' n' =
      etaH m n ≫ genQ (.pair (𝟙 (𝟙_ _)) (f ⊗ₘ g)) := by
  have h1 := natQ (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) f g
  have h2 : f ≫ (λ_ m').inv = (λ_ m).inv ≫ (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊙ᵣₘ f) := by
    change _ = _ ≫ (𝟙 _ ⊗ₘ f)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  calc _ = genQ (.pair (f ≫ (λ_ m').inv) (g ≫ 𝟙 n')) ≫ genQ (.ι (𝟙_ _) m' n') := by
        rw [etaH, pairQ_comp_assoc]
    _ = genQ (.pair ((λ_ m).inv ≫ (𝟙 (𝟙_ _) ⊙ᵣₘ f)) (𝟙 n ≫ g)) ≫
          genQ (.ι (𝟙_ _) m' n') := by
        rw [h2, Category.comp_id, Category.id_comp]
    _ = genQ (.pair (λ_ m).inv (𝟙 n)) ≫ genQ (.pair (𝟙 (𝟙_ _) ⊙ᵣₘ f) g) ≫
          genQ (.ι (𝟙_ _) m' n') := by
        rw [pairQ_comp_assoc]
    _ = _ := by rw [h1, etaH, Category.assoc]; rfl

lemma etaH_nat_ι (m a n : FGModuleCat.{0} ℚ) :
    genQ (k := ℚ) (.ι m a n) ≫ etaH m (a ⊙ₗ n) =
      etaH (m ⊙ᵣ a) n ≫ genQ (.pair (𝟙 (𝟙_ _)) (α_ m a n).hom) := by
  have h1 := natQ (λ_ m).inv (𝟙 a) (𝟙 n)
  have h2 := pentQ (𝟙_ (FGModuleCat.{0} ℚ)) m a n
  have h3 : (λ_ m).inv ⊙ᵣₘ 𝟙 a = (λ_ (m ⊙ᵣ a)).inv ≫ (αᵣ (𝟙_ (FGModuleCat.{0} ℚ)) m a).hom := by
    change (λ_ m).inv ⊗ₘ 𝟙 a = (λ_ (m ⊗ a)).inv ≫ (α_ _ m a).inv
    rw [tensorHom_id, leftUnitor_tensor_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h4 : 𝟙 a ⊙ₗₘ 𝟙 n = 𝟙 (a ⊙ₗ n) := id_tensorHom_id a n
  calc _ = (genQ (.ι m a n) ≫ genQ (.pair (λ_ m).inv (𝟙 a ⊙ₗₘ 𝟙 n))) ≫
          genQ (.ι (𝟙_ _) m (a ⊙ₗ n)) := by
        rw [h4, etaH, Category.assoc]
    _ = (genQ (.pair ((λ_ m).inv ⊙ᵣₘ 𝟙 a) (𝟙 n)) ≫
          genQ (.ι (𝟙_ (FGModuleCat.{0} ℚ) ⊙ᵣ m) a n)) ≫ genQ (.ι (𝟙_ _) m (a ⊙ₗ n)) := by
        rw [← h1]
        rfl
    _ = genQ (.pair (λ_ (m ⊙ᵣ a)).inv (𝟙 n)) ≫
          genQ (.pair (αᵣ (𝟙_ (FGModuleCat.{0} ℚ)) m a).hom (𝟙 n)) ≫
          genQ (.ι (𝟙_ (FGModuleCat.{0} ℚ) ⊙ᵣ m) a n) ≫ genQ (.ι (𝟙_ _) m (a ⊙ₗ n)) := by
        rw [pairQ_comp_assoc, h3, Category.comp_id, Category.assoc]
    _ = _ := by rw [← h2, etaH, Category.assoc]; rfl

lemma etaH_nat_ιInv (m a n : FGModuleCat.{0} ℚ) :
    genQ (k := ℚ) (.ιInv m a n) ≫ etaH (m ⊙ᵣ a) n =
      etaH m (a ⊙ₗ n) ≫ genQ (.pair (𝟙 (𝟙_ _)) (α_ m a n).inv) := by
  have h := etaH_nat_ι m a n
  calc _ = genQ (.ιInv m a n) ≫ etaH (m ⊙ᵣ a) n ≫ genQ (.pair (𝟙 (𝟙_ _)) (α_ m a n).hom) ≫
          genQ (.pair (𝟙 (𝟙_ _)) (α_ m a n).inv) := by
        rw [pairQ_comp, Category.comp_id, Iso.hom_inv_id, pairQ_id, Category.comp_id]
    _ = genQ (.ιInv m a n) ≫ genQ (.ι m a n) ≫ etaH m (a ⊙ₗ n) ≫
          genQ (.pair (𝟙 (𝟙_ _)) (α_ m a n).inv) := by
        rw [← Category.assoc (etaH _ _), ← h, Category.assoc]
    _ = _ := by rw [ιInvQ_ιQ_assoc]

lemma etaH_nat_gen {X Y : Ob} (e : Gen X Y) :
    genQ (k := ℚ) e ≫ etaH Y.fst Y.snd = etaH X.fst X.snd ≫ tambaraK.map (genMap e) := by
  cases e with
  | pair f g => exact etaH_nat_pair f g
  | ι m a n => exact etaH_nat_ι m a n
  | ιInv m a n => exact etaH_nat_ιInv m a n

/-- An object of the path category, as a pair. -/
def pOb (a : Paths Ob) : Ob := a

lemma etaH_nat_path {a b : Paths Ob} (p : a ⟶ b) :
    qV.map ((Free.embedding ℚ _).map p) ≫ etaH (pOb b).fst (pOb b).snd =
      etaH (pOb a).fst (pOb a).snd ≫ tambaraK.map (pathsL.map p) := by
  induction p using Paths.induction with
  | id =>
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  | comp p q ih =>
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
      etaH_nat_gen q, ← Category.assoc, ih, Category.assoc]
    rfl

/-- A finitely supported function on paths, as a morphism of `PreV`. -/
def ofF {a b : Paths Ob} (g : (a ⟶ b) →₀ ℚ) :
    (Free.embedding ℚ (Paths Ob)).obj a ⟶ (Free.embedding ℚ (Paths Ob)).obj b := g

lemma etaH_nat_pre {a b : Paths Ob}
    (f : (Free.embedding ℚ (Paths Ob)).obj a ⟶ (Free.embedding ℚ (Paths Ob)).obj b) :
    qV.map f ≫ etaH (pOb b).fst (pOb b).snd =
      etaH (pOb a).fst (pOb a).snd ≫ tambaraK.map (preL.map f) := by
  obtain ⟨g, rfl⟩ : ∃ g : (a ⟶ b) →₀ ℚ, ofF g = f := ⟨f, rfl⟩
  induction g using Finsupp.induction_linear with
  | zero =>
    have h0 : preL.map (ofF (0 : (a ⟶ b) →₀ ℚ)) = 0 := by
      change preMap (0 : (a ⟶ b) →₀ ℚ) = 0
      exact Finsupp.sum_zero_index
    change qV.map (0 : (Free.embedding ℚ (Paths Ob)).obj a ⟶ _) ≫ _ = _
    erw [h0, Functor.map_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl
  | add g₁ g₂ w₁ w₂ =>
    change qV.map (ofF g₁ + ofF g₂) ≫ _ = _ ≫ tambaraK.map (preL.map (ofF g₁ + ofF g₂))
    rw [preL_map_add, Functor.map_add, Functor.map_add]
    erw [Preadditive.add_comp, Preadditive.comp_add, w₁, w₂]
    rfl
  | single p r =>
    have hs : ofF (Finsupp.single p r) = r • (Free.embedding ℚ (Paths Ob)).map p :=
      (Finsupp.smul_single_one p r).symm
    have hp : preL.map ((Free.embedding ℚ (Paths Ob)).map p) = pathsL.map p :=
      (preMap_single p 1).trans (one_smul ℚ _)
    erw [hs, preL_map_smul, Functor.map_smul, Functor.map_smul, Linear.smul_comp,
      Linear.comp_smul, hp, etaH_nat_path]
    rfl

lemma etaV_nat {X Y : RTV} (f : X ⟶ Y) :
    f ≫ (etaV Y).hom = (etaV X).hom ≫ tambaraK.map (tambaraL.map f) := by
  obtain ⟨f', rfl⟩ := (CategoryTheory.Quotient.full_functor _).map_surjective f
  exact etaH_nat_pre f'

lemma tambaraL_etaH (m n : FGModuleCat.{0} ℚ) : tambaraL.map (etaH m n) = (λ_ (m ⊗ n)).inv := by
  rw [etaH, Functor.map_comp, tambaraL_genQ, tambaraL_genQ]
  change ((λ_ m).inv ⊗ₘ 𝟙 n) ≫ (α_ _ m n).hom = _
  rw [tensorHom_id, leftUnitor_tensor_inv]

lemma tambaraL_etaI (m n : FGModuleCat.{0} ℚ) : tambaraL.map (etaI m n) = (λ_ (m ⊗ n)).hom := by
  rw [etaI, Functor.map_comp, tambaraL_genQ, tambaraL_genQ]
  change (α_ _ m n).inv ≫ ((λ_ m).hom ⊗ₘ 𝟙 n) = _
  rw [tensorHom_id, leftUnitor_tensor_hom]

lemma tambaraL_conj (x y : Ob) (g : x.fst ⊗ x.snd ⟶ y.fst ⊗ y.snd) :
    tambaraL.map (etaH x.fst x.snd ≫ tambaraK.map g ≫ etaI y.fst y.snd) = g := by
  have e1 := tambaraL_etaH x.fst x.snd
  have e2 := tambaraL_etaI y.fst y.snd
  have e3 : tambaraL.map (tambaraK.map g) = 𝟙 _ ⊗ₘ g := tambaraL_genQ (.pair (𝟙 (𝟙_ _)) g)
  have e4 : (λ_ _).inv ≫ (𝟙 _ ⊗ₘ g) ≫ (λ_ _).hom = g := by
    rw [id_tensorHom, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  refine ((tambaraL.map_comp _ _).trans ?_).trans e4
  exact congrArg₂ (· ≫ ·) e1 ((tambaraL.map_comp _ _).trans (congrArg₂ (· ≫ ·) e3 e2))

/-- `tambaraL : Vec ⊠_Vec Vec → Vec` is fully faithful, with inverse `X ↦ (𝟙, X)`. -/
noncomputable def tambaraL_fullyFaithful : tambaraL.FullyFaithful where
  preimage {X Y} g := (etaV X).hom ≫ tambaraK.map g ≫ (etaV Y).inv
  map_preimage {X Y} g := tambaraL_conj (obV X) (obV Y) g
  preimage_map {X Y} f := by
    rw [← Category.assoc, ← etaV_nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Products

section System

open MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  CategoryTheory.RelativeTensor

section General

universe v₁ u₁

variable (k : Type) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- A monoidal category as a bimodule category over itself, middle associator the associator. -/
@[instance_reducible]
def regBimodule : BimoduleAction C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality_left f m d := by simp
  middleAssoc_naturality_mid c m m' g := by simp
  middleAssoc_naturality_right c m d d' h := by simp
  pentagon_left c c' m d := by simp
  pentagon_right c m d d' := by simp
  triangle_left m d := by simp
  triangle_right c m := by simp

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- `(m, n) ↦ m ⊗ n`, balanced by the associator `(m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n)`. -/
noncomputable def tensorBal : BalancedFunctor k C C C C where
  functor := curriedTensor C
  additive := ⟨fun {_ _ _ _} => by ext; simp⟩
  linear := ⟨fun {_ _} _ _ => by ext; simp⟩
  additive_obj _ := ⟨fun {_ _ _ _} => by simp⟩
  linear_obj _ := ⟨fun {_ _} _ _ => by simp⟩
  balancing m a n := α_ m a n
  naturality_left f a n := by simp
  naturality_mid m a a' g n := by simp
  naturality_right m a n n' h := by simp
  balancing_assoc m a a' n := by simp
  balancing_unit m n := by simp

@[simp]
lemma tensorBal_functor : (tensorBal k C).functor = curriedTensor C := rfl

@[simp]
lemma tensorBal_balancing (m a n : C) : (tensorBal k C).balancing m a n = α_ m a n := rfl

/-- `− ⊗ y` is left `C`-linear, lineator `d ⊗ (x ⊗ y) ≅ (d ⊗ x) ⊗ y`. -/
@[instance_reducible]
def flipLeftLinear (y : C) : ((tensorBal k C).functor.flip.obj y).LeftLinear C where
  μₗ d x := (α_ d x y).inv
  δₗ d x := (α_ d x y).hom
  μₗ_comp_δₗ d x := (α_ d x y).inv_hom_id
  δₗ_comp_μₗ d x := (α_ d x y).hom_inv_id

/-- `x ⊗ −` is right `C`-linear, lineator `(x ⊗ y) ⊗ d ≅ x ⊗ (y ⊗ d)`. -/
@[instance_reducible]
def objRightLinear (x : C) : ((tensorBal k C).functor.obj x).RightLinear C where
  μᵣ y d := (α_ x y d).hom
  δᵣ y d := (α_ x y d).inv
  μᵣ_comp_δᵣ y d := (α_ x y d).hom_inv_id
  δᵣ_comp_μᵣ y d := (α_ x y d).inv_hom_id

@[simp]
lemma flipLeftLinear_μₗ (y d x : C) :
    letI := flipLeftLinear k C y
    Functor.LaxLeftLinear.μₗ ((tensorBal k C).functor.flip.obj y) d x = (α_ d x y).inv := rfl

@[simp]
lemma objRightLinear_μᵣ (x y d : C) :
    letI := objRightLinear k C x
    Functor.LaxRightLinear.μᵣ ((tensorBal k C).functor.obj x) y d = (α_ x y d).hom := rfl

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
@[simp]
lemma regBimodule_middleAssoc (c m d : C) :
    letI := regBimodule C
    BimoduleAction.middleAssoc c m d = α_ c m d := rfl

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
@[simp]
lemma selfLeft_actionHomRight (c : C) {m m' : C} (f : m ⟶ m') : c ⊴ₗ f = c ◁ f := rfl

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
@[simp]
lemma selfRight_actionHomLeft {m m' : C} (f : m ⟶ m') (c : C) : f ⊵ᵣ c = f ▷ c := rfl

variable (G : Type) [Group G] [HasFiniteBiproducts C]

attribute [local instance] regBimodule

/-- The trivial `G`-extension of `C`: every `C_g = C`, every product `⊗_{g,h}` the tensor product
of `C`, every `α_{f,g,h}` the associator of `C`, given that `⊗` exhibits `C` as `C ⊠_C C`. -/
noncomputable def constSystem (h : (tensorBal k C).IsRelativeTensorProduct) :
    SystemOfProducts k C G (fun _ => C) where
  product _ _ _ _ := tensorBal k C
  leftLinear _ _ _ _ y := flipLeftLinear k C y
  rightLinear _ _ _ _ x := objRightLinear k C x
  leftLinear_naturality _ _ _ _ d x y y' φ := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  rightLinear_naturality _ _ _ _ x x' φ y d := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  balancing_leftLinear _ _ _ _ d x a y := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  balancing_rightLinear _ _ _ _ x a y d := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  leftLinear_rightLinear _ _ _ _ d x y d' := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  isRelativeTensorProduct _ _ _ _ := h
  associator _ _ _ _ _ _ _ _ _ _ := curriedAssociatorNatIso C
  associator_leftLinear _ _ _ _ _ _ _ _ _ _ d x y z := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  associator_rightLinear _ _ _ _ _ _ _ _ _ _ x y z d := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  associator_balancing_left _ _ _ _ _ _ _ _ _ _ x a y z := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal
  associator_balancing_right _ _ _ _ _ _ _ _ _ _ x y b z := by
    simp only [flipLeftLinear_μₗ, objRightLinear_μᵣ, regBimodule_middleAssoc,
      selfLeft_actionHomRight, selfRight_actionHomLeft]
    try simp
    try monoidal

end General

/-- `⊗ : Vec_ℚ × Vec_ℚ → Vec_ℚ` exhibits `Vec_ℚ` as `Vec_ℚ ⊠_{Vec_ℚ} Vec_ℚ`: the comparison
functor `tambaraL` out of Tambara's category is fully faithful, and every object is `L(𝟙, Y)`
up to `λ`. -/
theorem tensorBal_vec_isRelativeTensorProduct :
    (tensorBal ℚ (FGModuleCat.{0} ℚ)).IsRelativeTensorProduct := by
  refine ⟨tambaraL, NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _)
    (fun {n n'} g => ?_)) (fun {m m'} f => ?_), inferInstance, inferInstance,
    tambaraL_fullyFaithful.full, tambaraL_fullyFaithful.faithful, fun m a n => ?_,
    inferInstance, fun Y => ⟨1, fun _ => ptV (𝟙_ _) Y,
      (λ_ Y).inv ≫ biproduct.ι (fun _ : Fin 1 => tambaraL.obj (ptV (𝟙_ _) Y)) 0,
      biproduct.π (fun _ : Fin 1 => tambaraL.obj (ptV (𝟙_ _) Y)) 0 ≫ (λ_ Y).hom, ?_⟩⟩
  · exact (Category.comp_id _).trans ((tambaraL_genQ (.pair (𝟙 m) g)).trans
      ((id_tensorHom m g).trans (Category.id_comp _).symm))
  · refine NatTrans.ext (funext fun n => ?_)
    exact (Category.comp_id _).trans ((tambaraL_genQ (.pair f (𝟙 n))).trans
      ((tensorHom_id f n).trans (Category.id_comp _).symm))
  · exact (Category.comp_id _).trans ((tambaraL_genQ (.ι m a n)).trans (Category.id_comp _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg
      (fun t : 𝟙_ (FGModuleCat.{0} ℚ) ⊗ Y ⟶ Y => (λ_ Y).inv ≫ t)
      (biproduct.ι_π_self_assoc (fun _ : Fin 1 => tambaraL.obj (ptV (𝟙_ _) Y)) 0
        (λ_ Y).hom)).trans (λ_ Y).inv_hom_id)

attribute [local instance] regBimodule

/-- The trivial `ℤ/2`-extension `Vec_{ℤ/2}` of `Vec_ℚ` (ENO §8.6 with the trivial class): for each
`g ∈ ℤˣ ≅ ℤ/2`, `C_g = Vec_ℚ` as a `Vec_ℚ`-bimodule, `M_{g,h} : Vec ⊠_Vec Vec ≃ Vec` the tensor
product (an equivalence: `tensorBal_vec_isRelativeTensorProduct`), and `α_{f,g,h}` the
associator. The induced product on `⊕_g C_g` is that of `Vec_{ℤ/2}`. -/
noncomputable def systemOfProducts_vecZ2 :
    SystemOfProducts ℚ (FGModuleCat.{0} ℚ) ℤˣ (fun _ => FGModuleCat.{0} ℚ) :=
  constSystem ℚ (FGModuleCat.{0} ℚ) ℤˣ tensorBal_vec_isRelativeTensorProduct

end System

end RT.Witnesses.CategoryTheory.Monoidal.QuasiTensor
