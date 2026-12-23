import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.Comodule.GradedInjective
import Canon.Lemmas.Homology.ExtInterchange
import Canon.Models.Published5.SquareExtensions
import Canon.Published5.UniversalClass
import Canon.RingTheory.HopfAlgebra.Dieudonne.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the universal classes of Friedlander and Suslin
-/

noncomputable section

open CategoryTheory Abelian Limits Coalgebra
open scoped TensorProduct

universe u w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Published5

/-- The images of a class under two exact functors in turn. -/
theorem mapExactFunctor_mapExactFunctor {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [EnoughInjectives C] [HasExt.{w₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D]
    {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w₃} E] (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X Y : C} {n : ℕ} (e : Ext.{w₁} X Y n) :
    (e.mapExactFunctor F).mapExactFunctor G = e.mapExactFunctor (F ⋙ G) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨b, rfl⟩ := ExtExternal.exists_comp_extClass e
    have h := ExtExternal.shortExact_injective Y
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ih,
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact congrArg (fun c => (b.mapExactFunctor (F ⋙ G)).comp c rfl)
      (Ext.mapExactFunctor_extClass G (h.map_of_exact F))

/-- A class vanishes if and only if its image under an isomorphism does. -/
theorem comp_iso_eq_zero_iff {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y : C} (u : X ≅ Y)
    {d : ℕ} (e : Ext Y Y d) :
    (Ext.mk₀ u.hom).comp (e.comp (Ext.mk₀ u.inv) (add_zero d)) (zero_add d) = 0 ↔ e = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Ext.zero_comp, Ext.comp_zero]⟩
  have h₁ := congrArg (fun x => (Ext.mk₀ u.inv).comp (x.comp (Ext.mk₀ u.hom) (add_zero d))
    (zero_add d)) h
  simpa using h₁

variable {k : Type u} [Field k] {O : Type u}

section RelativeFrobenius

variable [CommRing O] [HopfAlgebra k O] (p : ℕ) [Fact p.Prime] [CharP k p]

open HopfAlgebra

/-- Maps out of the twist `O^(p)` of a ring are determined by their values at the elements
`x^(p)`. -/
theorem algHom_ext_twist {T : Type u} [CommRing T] [Algebra k T]
    {f g : FrobeniusTwist k p O →ₐ[k] T}
    (h : ∀ x, f (FrobeniusTwist.twist k p O x) = g (FrobeniusTwist.twist k p O x)) : f = g :=
  AlgHom.coe_ringHom_injective <| congrArg CommRingCat.Hom.hom <|
    PushoutCocone.IsColimit.hom_ext (Algebra.frobeniusTwistIsColimit k p O)
      (k := CommRingCat.ofHom (f : FrobeniusTwist k p O →+* T))
      (l := CommRingCat.ofHom (g : FrobeniusTwist k p O →+* T))
      (CommRingCat.hom_ext <| RingHom.ext fun c => (f.commutes c).trans (g.commutes c).symm)
      (CommRingCat.hom_ext <| RingHom.ext h)

/-- The first Frobenius kernel is the kernel of the relative Frobenius. -/
theorem frobeniusKernelIdeal_one : frobeniusKernelIdeal k O p 1 =
    (RingHom.ker (Bialgebra.counitAlgHom k (FrobeniusTwist k p O))).map (frobeniusMap k p O) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 fun z hz => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change x ^ p ^ 1 ∈ _
    rw [pow_one, ← frobeniusMap_twist k]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply, FrobeniusTwist.counit_twist,
      show counit (R := k) x = 0 from hx, zero_pow (Fact.out : p.Prime).ne_zero]
  · have h : (Ideal.Quotient.mkₐ k (frobeniusKernelIdeal k O p 1)).comp
        (frobeniusMap k p O : FrobeniusTwist k p O →ₐ[k] O) =
          (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k (FrobeniusTwist k p O)) :=
      algHom_ext_twist p fun x => by
        have hx := mk_pow_eq (k := k) p 1 x
        rw [pow_one] at hx
        refine (congrArg (Ideal.Quotient.mk _) (frobeniusMap_twist k p O x)).trans
          ((map_pow _ _ _).trans (hx.trans (congrArg (algebraMap k _) ?_)))
        exact (FrobeniusTwist.counit_twist k p O x).symm
    have hz' := AlgHom.congr_fun h z
    rw [AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.1 hz, map_zero] at hz'
    exact Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 hz')

end RelativeFrobenius

section GeneralLinear

open HopfAlgebra.GeneralLinearQuotient

/-- The coordinate ring `k[x_ij, y_ij] / (XY - 1, YX - 1)` of `GL_n` with the functions `x_ij`. -/
theorem isGeneralLinear_entry (k : Type u) [Field k] (n : ℕ) : IsGeneralLinear k (entry k n) :=
  ⟨⟨HopfAlgebra.comul_entry, HopfAlgebra.counit_entry⟩, fun A _ _ x =>
    ⟨(Module.GeneralLinearBasis.points k n A).symm x, fun i j =>
      congrArg (fun U : (Matrix (Fin n) (Fin n) A)ˣ => U.val i j)
        ((Module.GeneralLinearBasis.points k n A).apply_symm_apply x), fun _ hf =>
      (Module.GeneralLinearBasis.points k n A).injective (Units.ext (Matrix.ext fun i j =>
        (hf i j).trans (congrArg (fun U : (Matrix (Fin n) (Fin n) A)ˣ => U.val i j)
          ((Module.GeneralLinearBasis.points k n A).apply_symm_apply x)).symm))⟩⟩

variable [CommRing O] [HopfAlgebra k O] {n : ℕ} {g : Fin n → Fin n → O} {A : Type u} [CommRing A]

/-- Two homomorphisms of algebras out of the coordinate ring of `GL_n` are equal if they agree at
the coordinate functions. -/
theorem IsGeneralLinear.algHom_ext (hg : IsGeneralLinear k g) [Algebra k A] {f f' : O →ₐ[k] A}
    (h : ∀ i j, f (g i j) = f' (g i j)) : f = f' := by
  obtain ⟨_, -, hu⟩ := hg.2 A (Units.map f.mapMatrix.toMonoidHom (comatrixUnit hg.1))
  exact (hu f fun i j => rfl).trans (hu f' fun i j => (h i j).symm).symm

/-- Two homomorphisms of rings out of the coordinate ring of `GL_n` are equal if they agree at the
scalars and the coordinate functions. -/
theorem IsGeneralLinear.ringHom_ext (hg : IsGeneralLinear k g) {f f' : O →+* A}
    (h : ∀ c, f (algebraMap k O c) = f' (algebraMap k O c)) (h' : ∀ i j, f (g i j) = f' (g i j)) :
    f = f' := by
  let _ : Algebra k A := (f.comp (algebraMap k O)).toAlgebra
  let F : O →ₐ[k] A := { f with commutes' := fun _ => rfl }
  let F' : O →ₐ[k] A := { f' with commutes' := fun c => (h c).symm }
  exact congrArg AlgHom.toRingHom (hg.algHom_ext (f := F) (f' := F') h')

/-- The `r`-th Frobenius kernel of `GL_n` has the equations `x_ij ^ p ^ r = δ_ij`. -/
theorem frobeniusKernelIdeal_eq (hg : IsGeneralLinear k g) (p r : ℕ) [Fact p.Prime] [CharP k p] :
    frobeniusKernelIdeal k O p r =
      Ideal.span (Set.range fun ij : Fin n × Fin n =>
        g ij.1 ij.2 ^ p ^ r - if ij.1 = ij.2 then 1 else 0) := by
  have := RingHom.domain_nontrivial (Bialgebra.counitAlgHom k O).toRingHom
  have := charP_of_injective_algebraMap' k (A := O) p
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    set J := Ideal.span (Set.range fun ij : Fin n × Fin n =>
        g ij.1 ij.2 ^ p ^ r - if ij.1 = ij.2 then 1 else 0) with hJ
    have h : (Ideal.Quotient.mk J).comp (iterateFrobenius O p r) =
        ((algebraMap k (O ⧸ J)).comp (iterateFrobenius k p r)).comp
          (Bialgebra.counitAlgHom k O).toRingHom := by
      refine hg.ringHom_ext (fun c => ?_) fun i j => ?_
      · simp [iterateFrobenius_def]
      · have hij : g i j ^ p ^ r - (if i = j then 1 else 0) ∈ J :=
          Ideal.subset_span ⟨(i, j), rfl⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at hij
        simp only [RingHom.comp_apply, iterateFrobenius_def, hij, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Bialgebra.counitAlgHom_apply, hg.1.2]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]
    have h' := RingHom.congr_fun h y
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Bialgebra.counitAlgHom_apply, show counit (R := k) y = 0 from hy, map_zero,
      Ideal.Quotient.eq_zero_iff_mem] at h'
    exact h'
  · rintro _ ⟨ij, rfl⟩
    refine Ideal.subset_span ⟨g ij.1 ij.2 - if ij.1 = ij.2 then 1 else 0, ?_, ?_⟩
    · change counit (R := k) _ = 0
      rw [map_sub, hg.1.2]
      split_ifs <;> simp
    · simp only [sub_pow_char_pow]
      split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

end GeneralLinear

section Twist

variable [CommRing O] [HopfAlgebra k O] (p r : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
  {g : Fin n → Fin n → O} (hg : FDComod.IsComatrix (k := k) g)

/-- The coaction of the twist on a basis vector: `e_j ↦ ∑ e_i ⊗ g_ij ^ p ^ r`. -/
theorem coact_frobeniusTwist (j : Fin n) :
    (frobeniusTwist p r hg).coact (Pi.single j (1 : k) : Fin n → k) =
      ∑ i, (Pi.single i (1 : k) : Fin n → k) ⊗ₜ[k] (g i j ^ p ^ r) :=
  FDComod.ofMatrix_coact_single _ (isComatrix_pow p r hg) j

/-- The twist with index zero is the representation itself. -/
theorem frobeniusTwist_zero : frobeniusTwist p 0 hg = (FDComod.ofMatrix g hg).toComod := by
  have h : (fun i j => g i j ^ p ^ 0) = g := by simp
  unfold frobeniusTwist
  congr!

end Twist

/-- A linear form `φ` on `O` acts on the representation by the matrix `g` as the matrix `φ(g)`. -/
theorem dualAction_ofMatrix [Ring O] [Bialgebra k O] {n : ℕ} {g : Fin n → Fin n → O}
    (hg : FDComod.IsComatrix (k := k) g) (φ : Hopf.Dual k O) (v : Fin n → k) :
    dualAction (FDComod.ofMatrix g hg).toComod φ v =
      (Matrix.of fun i j => φ (g i j)).mulVec v := by
  let A : Module.End k (Fin n → k) := dualAction (FDComod.ofMatrix g hg).toComod φ
  refine LinearMap.congr_fun (f := A) (g := (Matrix.of fun i j => φ (g i j)).mulVecLin)
    ((Pi.basisFun k (Fin n)).ext fun j => ?_) v
  rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  refine (Hopf.Dual.comoduleRep_apply _ _ _ φ _).trans ?_
  rw [FDComod.ofMatrix_coact_single]
  ext i
  simp [Pi.single_apply, Matrix.col]

section Trivial

variable [CommRing O] [HopfAlgebra k O] [Algebra.FiniteType k O] (p r : ℕ) [Fact p.Prime]
  [CharP k p] {n : ℕ} {g : Fin n → Fin n → O} (hg : FDComod.IsComatrix (k := k) g)

/-- A Frobenius kernel acts trivially on a representation if and only if its matrix is the identity
there. -/
theorem isTrivialOn_ofMatrix_iff :
    IsTrivialOn (frobeniusKernelHom k O p r) (FDComod.ofMatrix g hg).toComod ↔
      ∀ i j, Ideal.Quotient.mk (frobeniusKernelIdeal k O p r) (g i j) = if i = j then 1 else 0 := by
  refine ⟨fun h i j => ?_, fun h φ m => (dualAction_ofMatrix hg _ _).trans ?_⟩
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    have h₁ := congrFun ((dualAction_ofMatrix hg _ _).symm.trans
      (h ((Hopf.Dual.linearEquiv k _).symm φ) (Pi.single j 1 : Fin n → k))) i
    rw [Matrix.mulVec_single_one] at h₁
    rw [map_sub, sub_eq_zero]
    refine h₁.trans ((congrArg (φ 1 * ·) (Pi.single_apply j (1 : k) i)).trans ?_)
    split_ifs <;> simp
  · have h₁ : (Matrix.of fun i j => frobeniusKernelHom k O p r φ (g i j)) =
        φ (1 : O ⧸ frobeniusKernelIdeal k O p r) • (1 : Matrix (Fin n) (Fin n) k) := by
      ext i j
      refine (congrArg φ (h i j)).trans ?_
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [h₁]
    exact (Matrix.smul_mulVec _ _ (m : Fin n → k)).trans (congrArg _ (Matrix.one_mulVec _))

/-- The `r`-th Frobenius kernel acts trivially on the `r`-th Frobenius twist. -/
theorem isTrivialOn_frobeniusTwist :
    IsTrivialOn (frobeniusKernelHom k O p r) (frobeniusTwist p r hg) :=
  (isTrivialOn_ofMatrix_iff p r _).2 fun i j => by
    rw [map_pow, mk_pow_eq, hg.2]
    split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

end Trivial

/-- The `(r + 1)`-th Frobenius kernel of `GL_n` does not act trivially on the `r`-th twist. -/
theorem not_isTrivialOn_frobeniusTwist [CommRing O] [HopfAlgebra k O] [Algebra.FiniteType k O]
    (p r n : ℕ) [Fact p.Prime] [CharP k p] {g : Fin (n + 1) → Fin (n + 1) → O}
    (hg : IsGeneralLinear k g) :
    ¬ IsTrivialOn (frobeniusKernelHom k O p (r + 1)) (frobeniusTwist p r hg.1) := by
  intro h
  have h₁ := (isTrivialOn_ofMatrix_iff p (r + 1) _).1 h 0 0
  rw [if_pos rfl, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h₁
  let R := AddMonoidAlgebra k (ZMod (p ^ (r + 1)))
  let u : Rˣ := Units.map (AddMonoidAlgebra.of k (ZMod (p ^ (r + 1))))
    (toUnits (Multiplicative.ofAdd 1))
  have hu : ∀ m : ℕ, (u : R) ^ m = AddMonoidAlgebra.single (m : ZMod (p ^ (r + 1))) 1 := fun m => by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
    rfl
  obtain ⟨f, hf, -⟩ := hg.2 R (Units.map (Matrix.scalar (Fin (n + 1))).toMonoidHom u)
  replace hf : ∀ i j, f (g i j) = if i = j then (u : R) else 0 := fun i j =>
    (hf i j).trans (by simp [Matrix.scalar_apply, Matrix.diagonal_apply])
  have h₃ : frobeniusKernelIdeal k O p (r + 1) ≤ RingHom.ker f := by
    rw [frobeniusKernelIdeal_eq hg, Ideal.span_le]
    rintro _ ⟨ij, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, hf]
    split_ifs
    · rw [hu, ZMod.natCast_self, map_one, sub_eq_zero]
      rfl
    · simp [(Fact.out : p.Prime).ne_zero]
  have h₄ := h₃ h₁
  rw [RingHom.mem_ker, map_sub, map_pow, hf, if_pos rfl, hu, map_one, sub_eq_zero] at h₄
  have h₅ : ((p ^ r : ℕ) : ZMod (p ^ (r + 1))) = 0 :=
    AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) h₄
  rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at h₅
  omega

section Restriction

/-- An algebra of linear forms that vanish on the ideal of a closed subgroup scheme `Spec B` maps to
`B^*`. -/
theorem exists_dualMap_comp_eq [AddCommGroup O] [Module k O] [Coalgebra k O] {B : Type u}
    [AddCommGroup B] [Module k B] [Coalgebra k B] {φ : O →ₗc[k] B} {H : Type u} [Ring H]
    [Algebra k H] {θ : H →ₐ[k] Hopf.Dual k O} (hφ : Function.Surjective φ)
    (h : ∀ x, ∀ y ∈ LinearMap.ker φ.toLinearMap, θ x y = 0) :
    ∃ χ : H →ₐ[k] Hopf.Dual k B, θ = (dualMap φ).comp χ := by
  have hι : Function.Injective (dualMap φ) := fun f f' hf => DFunLike.ext _ _ fun x => by
    obtain ⟨y, rfl⟩ := hφ x
    exact DFunLike.congr_fun hf y
  have hr : ∀ x, θ x ∈ (dualMap φ).range := fun x =>
    ⟨(Hopf.Dual.linearEquiv k B).symm ((φ.toLinearMap.ker.liftQ (Hopf.Dual.linearEquiv k O (θ x))
      (h x)) ∘ₗ (φ.toLinearMap.quotKerEquivOfSurjective hφ).symm.toLinearMap),
      DFunLike.ext _ _ fun y => (congrArg (φ.toLinearMap.ker.liftQ _ (h x))
        ((φ.toLinearMap.quotKerEquivOfSurjective hφ).symm_apply_eq.2 rfl :
          _ = Submodule.Quotient.mk y)).trans (φ.toLinearMap.ker.liftQ_apply _ _)⟩
  refine ⟨(AlgEquiv.ofInjective _ hι).symm.toAlgHom.comp (θ.codRestrict _ hr),
    AlgHom.ext fun x => ?_⟩
  exact (congrArg Subtype.val ((AlgEquiv.ofInjective _ hι).apply_symm_apply ⟨θ x, hr x⟩)).symm

variable [AddCommMonoid O] [Module k O] [Coalgebra k O] {H H' : Type u} [Ring H] [Algebra k H]
  [Ring H'] [Algebra k H'] {ψ : H →ₐ[k] Hopf.Dual k O} {θ : H' →ₐ[k] Hopf.Dual k O}

/-- A class that vanishes on `H` vanishes on every algebra over `H`. -/
theorem mapExactFunctor_eq_zero_of_comp {χ : H' →ₐ[k] H} (hθ : θ = ψ.comp χ)
    {M N : Comod.{u, u, u} k O} {d : ℕ} {e : Ext M N d}
    (h : e.mapExactFunctor (restrictRep ψ) = 0) : e.mapExactFunctor (restrictRep θ) = 0 := by
  subst hθ
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} χ.toRingHom) :=
    ⟨fun _ _ _ => ⟨inferInstance⟩⟩
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{u} χ.toRingHom) :=
    ⟨fun _ _ _ => ⟨inferInstance⟩⟩
  have h₁ := mapExactFunctor_mapExactFunctor (restrictRep ψ)
    (ModuleCat.restrictScalars.{u} χ.toRingHom) e
  rw [h, Ext.mapExactFunctor_zero] at h₁
  exact h₁.symm

end Restriction

section Kernels

variable [CommRing O] [HopfAlgebra k O] (p : ℕ) [Fact p.Prime] [CharP k p]

open HopfAlgebra

omit [CharP k p] in
theorem frobeniusKernelIdeal_anti {s t : ℕ} (h : s ≤ t) :
    frobeniusKernelIdeal k O p t ≤ frobeniusKernelIdeal k O p s := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hy' : y ^ p ^ s ∈ frobeniusKernelIdeal k O p s := Ideal.subset_span ⟨y, hy, rfl⟩
  change y ^ p ^ (s + d) ∈ _
  rw [pow_add, pow_mul]
  exact Ideal.pow_mem_of_mem _ hy' _ (pow_pos (Fact.out : p.Prime).pos d)

variable {p} {r : ℕ}

/-- An algebra of linear forms that vanish on the ideal of a Frobenius kernel maps to the group
algebra of the kernel. -/
theorem exists_frobeniusKernelHom_comp_eq {H : Type u} [Ring H] [Algebra k H]
    {θ : H →ₐ[k] Hopf.Dual k O} (h : ∀ x, ∀ y ∈ frobeniusKernelIdeal k O p r, θ x y = 0) :
    ∃ χ : H →ₐ[k] Hopf.Dual k (O ⧸ frobeniusKernelIdeal k O p r),
      θ = (frobeniusKernelHom k O p r).comp χ :=
  exists_dualMap_comp_eq Ideal.Quotient.mk_surjective fun x y hy =>
    h x y (Ideal.Quotient.eq_zero_iff_mem.1 hy)

theorem frobeniusKernelHom_eq_zero (x : Hopf.Dual k (O ⧸ frobeniusKernelIdeal k O p r)) {y : O}
    (hy : y ∈ frobeniusKernelIdeal k O p r) : frobeniusKernelHom k O p r x y = 0 :=
  (congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 hy)).trans (map_zero x)

end Kernels

section Split

variable [AddCommMonoid O] [Module k O] [Coalgebra k O] {H : Type u} [Ring H] [Bialgebra k H]
  {ψ : H →ₐ[k] Hopf.Dual k O}

/-- The class of an extension vanishes where the group acts trivially on the extension. -/
theorem mapExactFunctor_extClass_eq_zero {S : ShortComplex (Comod.{u, u, u} k O)}
    (hS : S.ShortExact) (h : IsTrivialOn ψ S.X₂) :
    hS.extClass.mapExactFunctor (restrictRep ψ) = 0 := by
  have hg : Function.Surjective (Comod.Hom.toLinearMap S.g) :=
    (ModuleCat.epi_iff_surjective _).1 (hS.map_of_exact (Comod.forget k O)).epi_g
  obtain ⟨s, hs⟩ := (Comod.Hom.toLinearMap S.g).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hg)
  have hs' : ∀ x, Comod.Hom.toLinearMap S.g (s x) = x := LinearMap.congr_fun hs
  have h₃ : IsTrivialOn ψ S.X₃ := fun x m => by
    conv_lhs => rw [← hs' m, ← map_dualAction, h, map_smul, hs']
  let t : (restrictRep ψ).obj S.X₃ ⟶ (restrictRep ψ).obj S.X₂ :=
    ModuleCat.ofHom (X := RestrictedCarrier ψ S.X₃) (Y := RestrictedCarrier ψ S.X₂)
      { toFun := s
        map_add' := map_add s
        map_smul' := fun x m => (congrArg s (h₃ x m)).trans ((map_smul s _ _).trans (h x _).symm) }
  exact (Ext.mapExactFunctor_extClass _ hS).trans
    ((extClass_eq_zero_iff (hS.map_of_exact (restrictRep ψ))).2
      ⟨t, ModuleCat.hom_ext (LinearMap.ext hs')⟩)

end Split

section Coefficient

variable [AddCommMonoid O] [Module k O] [Coalgebra k O] {H : Type u} [Ring H] [Bialgebra k H]
  {ψ : H →ₐ[k] Hopf.Dual k O} {M : Comod.{u, u, u} k O} (hM : IsTrivialOn ψ M)

/-- A form at a vector. -/
theorem vectorHom_formHom (v : M) (l : M →ₗ[k] k) :
    vectorHom hM v ≫ formHom hM l = l v • 𝟙 (Bialgebra.trivialModule k H) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c =>
    (Bialgebra.trivialModuleEquiv k H).injective ?_)
  refine ((Bialgebra.trivialModuleEquiv k H).apply_symm_apply _).trans ((l.map_smul _ v).trans ?_)
  refine Eq.trans ?_ ((Bialgebra.trivialModuleEquiv k H).map_smul (l v) c).symm
  exact mul_comm _ _

/-- The coefficients of the identity are the values of the forms at the vectors. -/
theorem matrixCoefficient_id (v : M) (l : M →ₗ[k] k) :
    matrixCoefficient hM v l (Ext.mk₀ (𝟙 M)) =
      l v • Ext.mk₀ (𝟙 (Bialgebra.trivialModule k H)) := by
  rw [matrixCoefficient, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp,
    Ext.mk₀_comp_mk₀, vectorHom_formHom, Ext.mk₀_smul]

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι k M)

/-- The identity of a trivial representation in a basis. -/
theorem sum_formHom_vectorHom :
    ∑ i, formHom hM (b.coord i) ≫ vectorHom hM (b i) = 𝟙 ((restrictRep ψ).obj M) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact (Finset.sum_congr rfl fun i _ => congrArg (· • b i)
    ((Bialgebra.trivialModuleEquiv k H).apply_symm_apply _)).trans (b.sum_repr m)

include b in
/-- The coefficients of a product of classes are the entries of the product of the matrices of
coefficients. -/
theorem matrixCoefficient_comp (v : M) (l : M →ₗ[k] k) {c d : ℕ} (e : Ext M M c) (f : Ext M M d)
    {m : ℕ} (h : c + d = m) :
    matrixCoefficient hM v l (e.comp f h) =
      ∑ i, (matrixCoefficient hM v (b.coord i) e).comp (matrixCoefficient hM (b i) l f) h := by
  have h₁ : (e.mapExactFunctor (restrictRep ψ)).comp (f.mapExactFunctor (restrictRep ψ)) h =
      ∑ i, ((e.mapExactFunctor (restrictRep ψ)).comp (Ext.mk₀ (formHom hM (b.coord i)))
        (add_zero c)).comp ((Ext.mk₀ (vectorHom hM (b i))).comp
          (f.mapExactFunctor (restrictRep ψ)) (zero_add d)) h := by
    conv_lhs => rw [← Ext.mk₀_id_comp (f.mapExactFunctor (restrictRep ψ)),
      ← sum_formHom_vectorHom hM b]
    rw [Ext.mk₀_sum, Ext.sum_comp, Ext.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero]
  rw [matrixCoefficient, Ext.mapExactFunctor_comp, h₁, Ext.sum_comp, Ext.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrixCoefficient, matrixCoefficient, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc _ _ _ (zero_add c) h (by omega)]

/-- A class on `H` is the sum of its coefficients in a basis, each as a map from `M` to `M`. -/
theorem mapExactFunctor_eq_sum {d : ℕ} (e : Ext M M d) :
    e.mapExactFunctor (restrictRep ψ) = ∑ i, ∑ j, (Ext.mk₀ (formHom hM (b.coord i))).comp
      ((matrixCoefficient hM (b i) (b.coord j) e).comp (Ext.mk₀ (vectorHom hM (b j)))
        (add_zero d)) (zero_add d) := by
  conv_lhs => rw [← Ext.mk₀_id_comp (e.mapExactFunctor (restrictRep ψ)),
    ← sum_formHom_vectorHom hM b, Ext.mk₀_sum, Ext.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Ext.comp_mk₀_id (e.mapExactFunctor (restrictRep ψ)),
    ← sum_formHom_vectorHom hM b, Ext.mk₀_sum, Ext.comp_sum, Ext.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [matrixCoefficient, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero]

include b in
/-- A class vanishes on `H` if and only if all its coefficients vanish. -/
theorem mapExactFunctor_eq_zero_iff {d : ℕ} (e : Ext M M d) :
    e.mapExactFunctor (restrictRep ψ) = 0 ↔ ∀ v l, matrixCoefficient hM v l e = 0 :=
  ⟨fun h v l => by rw [matrixCoefficient, h, Ext.zero_comp, Ext.comp_zero], fun h => by
    simp only [mapExactFunctor_eq_sum hM b e, h, Ext.zero_comp, Ext.comp_zero,
      Finset.sum_const_zero]⟩

end Coefficient

section Linear

variable [AddCommMonoid O] [Module k O] [Coalgebra k O] {H : Type u} [Ring H] [Algebra k H]
  (ψ : H →ₐ[k] Hopf.Dual k O)

/-- Restriction is linear over `k`. -/
instance : (restrictRep ψ).Linear k where
  map_smul {M N} f c := ModuleCat.hom_ext <| LinearMap.ext fun m => by
    have h : dualAction N (ψ (algebraMap k H c)) (Comod.Hom.toLinearMap f m) =
        c • Comod.Hom.toLinearMap f m := by
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    exact h.symm

end Linear

section Universal

variable [CommRing O] [HopfAlgebra k O] {p r : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
  {g : Fin n → Fin n → O} {hg : IsGeneralLinear k g}
  {e : Ext (frobeniusTwist p (r + 1) hg.1) (frobeniusTwist p (r + 1) hg.1) (2 * p ^ r)}

/-- A universal class is not zero. -/
theorem IsUniversalClass.ne_zero (he : IsUniversalClass p r hg e) : e ≠ 0 := by
  rintro rfl
  exact he (Ext.mapExactFunctor_zero _ _ _ _)

/-- The non-zero multiples of a universal class are universal. -/
theorem isUniversalClass_smul_iff {c : k} (hc : c ≠ 0) :
    IsUniversalClass p r hg (c • e) ↔ IsUniversalClass p r hg e := by
  rw [IsUniversalClass, IsUniversalClass, Functor.mapExactFunctor_smul, Ne, Ne,
    smul_eq_zero_iff_right hc]

/-- A class is universal if and only if it does not vanish on the subgroup scheme of `GL_n` with the
equations `x_ij ^ p = δ_ij`. -/
theorem isUniversalClass_iff {B : Type u} [CommRing B] [HopfAlgebra k B] {φ : O →ₐc[k] B}
    (hφ : Function.Surjective φ)
    (hI : RingHom.ker φ = Ideal.span (Set.range fun ij : Fin n × Fin n =>
      g ij.1 ij.2 ^ p - if ij.1 = ij.2 then 1 else 0)) :
    IsUniversalClass p r hg e ↔
      e.mapExactFunctor (restrictRep (dualMap (φ : O →ₗc[k] B))) ≠ 0 := by
  have h := frobeniusKernelIdeal_eq hg p 1
  rw [pow_one, ← hI] at h
  obtain ⟨χ, hχ⟩ := exists_dualMap_comp_eq (φ := (φ : O →ₗc[k] B)) hφ
    (θ := frobeniusKernelHom k O p 1) fun x y hy =>
      frobeniusKernelHom_eq_zero x (h ▸ hy : y ∈ frobeniusKernelIdeal k O p 1)
  obtain ⟨χ', hχ'⟩ := exists_frobeniusKernelHom_comp_eq (θ := dualMap (φ : O →ₗc[k] B))
    fun x y hy => (congrArg x (h ▸ hy : y ∈ RingHom.ker φ)).trans (map_zero x)
  exact not_congr ⟨mapExactFunctor_eq_zero_of_comp hχ', mapExactFunctor_eq_zero_of_comp hχ⟩

/-- A representation with a basis on which `GL_n` acts by the matrix `x_ij ^ p ^ (r + 1)` is the
twist, and its classes are universal if they do not vanish on the first Frobenius kernel. -/
theorem exists_iso_isUniversalClass_iff {M : Comod.{u, u, u} k O} (b : Module.Basis (Fin n) k M)
    (hM : ∀ j, M.coact (b j) = ∑ i, b i ⊗ₜ[k] (g i j ^ p ^ (r + 1))) :
    ∃ u : frobeniusTwist p (r + 1) hg.1 ≅ M,
      (∀ j, Comod.Hom.toLinearMap u.hom (Pi.single j 1 : Fin n → k) = b j) ∧
        ∀ e : Ext M M (2 * p ^ r), IsUniversalClass p r hg
          ((Ext.mk₀ u.hom).comp (e.comp (Ext.mk₀ u.inv) (add_zero _)) (zero_add _)) ↔
            e.mapExactFunctor (restrictRep (frobeniusKernelHom k O p 1)) ≠ 0 := by
  have hb : ∀ j, b.equivFun.symm (Pi.single j 1) = b j := fun j => by
    simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
  have h : M.coact ∘ₗ b.equivFun.symm.toLinearMap = b.equivFun.symm.toLinearMap.rTensor O ∘ₗ
      (FDComod.ofMatrix _ (isComatrix_pow p (r + 1) hg.1)).coact :=
    (Pi.basisFun k (Fin n)).ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply, LinearEquiv.coe_coe, hb,
        hM, FDComod.ofMatrix_coact_single, map_sum]
      exact Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] _) (hb i).symm
  refine ⟨Comod.isoOfLinearEquiv (M := frobeniusTwist p (r + 1) hg.1) b.equivFun.symm h, hb,
    fun e => not_congr ?_⟩
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀]
  exact comp_iso_eq_zero_iff ((restrictRep _).mapIso _) _

/-- On the `(r + 1)`-th Frobenius kernel some coefficient of a universal class is not zero. -/
theorem IsUniversalClass.exists_matrixCoefficient_ne_zero [Algebra.FiniteType k O]
    (he : IsUniversalClass p r hg e) :
    ∃ v l, matrixCoefficient (isTrivialOn_frobeniusTwist p (r + 1) hg.1) v l e ≠ 0 := by
  by_contra! h
  have hr := frobeniusKernelIdeal_anti (k := k) (O := O) p (Nat.le_add_left 1 r)
  obtain ⟨χ, hχ⟩ := exists_frobeniusKernelHom_comp_eq (θ := frobeniusKernelHom k O p 1)
    fun x y hy => frobeniusKernelHom_eq_zero x (hr hy)
  exact he (mapExactFunctor_eq_zero_of_comp hχ
    ((mapExactFunctor_eq_zero_iff _ (Pi.basisFun k (Fin n)) e).2 h))

end Universal

section Torus

/-- The Laurent polynomials `k[ℤ] = k[x, x⁻¹]` are the coordinate ring of `GL_1`. -/
theorem isGeneralLinear_single :
    IsGeneralLinear k fun _ _ : Fin 1 => AddMonoidAlgebra.single (1 : ℤ) (1 : k) := by
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun A _ _ x => ?_⟩
  · simp
  · simp [Subsingleton.elim i j]
  · let u : Aˣ := Units.map Matrix.detMonoidHom x
    have hu : ∀ i j, (u : A) = x.val i j := fun i j => by
      simp [u, Subsingleton.elim i 0, Subsingleton.elim j 0]
    refine ⟨AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u)), fun i j => ?_,
      fun f hf => (AddMonoidAlgebra.lift k A ℤ).symm_apply_eq.1 (MonoidHom.ext_mint ?_)⟩
    · rw [AddMonoidAlgebra.lift_single, ← hu i j]
      simp
    · exact (hf 0 0).trans ((hu 0 0).symm.trans (by simp))

/-- `GL_1` has no universal classes, as its representations are semisimple. -/
theorem not_isUniversalClass_one {p r : ℕ} [Fact p.Prime] [CharP k p]
    (e : Ext (frobeniusTwist p (r + 1) (isGeneralLinear_single (k := k)).1)
      (frobeniusTwist p (r + 1) (isGeneralLinear_single (k := k)).1) (2 * p ^ r)) :
    ¬ IsUniversalClass p r isGeneralLinear_single e := fun he => by
  refine he.ne_zero ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (mul_ne_zero two_ne_zero (pow_ne_zero r (Fact.out : p.Prime).ne_zero))
  clear he
  revert e
  rw [hd]
  exact fun e => e.eq_zero_of_injective

end Torus

section Squares

open AdditiveGroupHopf Polynomial DualNumber

variable {k : Type} [Field k] [CharP k 2] {O : Type} [CommRing O] [HopfAlgebra k O]
  {g : Fin 2 → Fin 2 → O} (hg : FDComod.IsComatrix (k := k) g) (π : O →ₐc[k] k[X]) {m : ℕ}
  (hm : m ≠ 0)

/-- In characteristic two the divided square of `V = k²` is an extension of the twist `V^(1)` by
`Λ² V`, and the symmetric square is one of `Λ² V` by the twist: their product in
`Ext²(V^(1), V^(1))`. -/
def squareClass : Ext (frobeniusTwist 2 1 hg) (frobeniusTwist 2 1 hg) 2 :=
  (shortExact_divSquare hg (isComatrix_pow 2 1 hg)).extClass.comp
    (shortExact_symSquare hg (isComatrix_pow 2 1 hg)).extClass rfl

include hm in
/-- The class of the squares is not zero on a group scheme that contains the matrices
`[[1, x ^ m], [0, 1]]`. -/
theorem mapExactFunctor_squareClass_ne_zero
    (hπ : ∀ i j, π (g i j) = ![![1, X ^ m], ![0, 1]] i j) :
    (squareClass hg).mapExactFunctor
      (restrictRep ((dualMap (π : O →ₗc[k] k[X])).comp (coeffHom k hm))) ≠ 0 := by
  set θ := (dualMap (π : O →ₗc[k] k[X])).comp (coeffHom k hm)
  have hθ : ∀ (y : k[ε]) x, θ y x = y.fst * (π x).coeff 0 + y.snd * (π x).coeff m := fun y x =>
    coeffHom_apply k hm y (π x)
  have h₀₀ : π (g 0 0) = 1 := hπ 0 0
  have h₀₁ : π (g 0 1) = X ^ m := hπ 0 1
  have h₁₀ : π (g 1 0) = 0 := hπ 1 0
  have h₁₁ : π (g 1 1) = 1 := hπ 1 1
  have h := isComatrix_pow 2 1 hg
  have hL : ∀ (y : k[ε]) (x : Fin 1 → k),
      dualAction (FDComod.ofMatrix _ (isComatrix_squares hg).1).toComod (θ y) x = y.fst • x := by
    intro y x
    rw [dualAction_ofMatrix]
    ext i
    simp [Matrix.mulVec, dotProduct, hθ, extSquare, h₀₀, h₀₁, h₁₀, h₁₁, coeff_one, hm,
      Subsingleton.elim i 0]
  let i₀ (x : Fin 1 → k) : k[ε] := x 0 • ε
  have hi₀ : ∀ x z, θ (i₀ x) z = x 0 * (π z).coeff m := fun x z => by simp [hθ, i₀]
  let i : RestrictedCarrier θ (FDComod.ofMatrix _ (isComatrix_squares hg).1).toComod →ₗ[k[ε]]
      k[ε] :=
    { toFun := i₀
      map_add' := fun x y => add_smul _ _ _
      map_smul' := fun y (x : Fin 1 → k) => (congrArg i₀ (hL y x)).trans (by
          ext <;> simp [i₀, mul_comm]) }
  refine fun h₀ => extClass_comp_extClass_ne_zero
    ((shortExact_divSquare hg h).map_of_exact (restrictRep θ))
    ((shortExact_symSquare hg h).map_of_exact (restrictRep θ)) (r := (ε : k[ε])) (i := i)
    (a := (Pi.single 2 1 : Fin 3 → k)) (b := (Pi.single 2 1 : Fin 3 → k)) ?_ ?_ ?_ ?_ rfl ?_
  · intro (x : Fin 1 → k)
    refine (dualAction_ofMatrix (isComatrix_squares hg).2.2 (θ (i₀ x)) _).trans ?_
    refine Eq.trans ?_ (show (Fin.append x 0 : Fin (1 + 2) → k) = _ from rfl)
    rw [Matrix.mulVec_single_one]
    ext j
    fin_cases j <;>
      simp [hi₀, divSquare, Matrix.col, h₀₁, h₁₁, coeff_one, hm, ← pow_mul, coeff_X_pow] <;> rfl
  · exact fun (x : Fin 1 → k) =>
      ((hL ε x).trans (congrArg (· • x) (fst_eps (R := k)))).trans (zero_smul k x)
  · intro x
    refine (dualAction_ofMatrix h _ _).trans ?_
    have h₂ : Matrix.of (fun i j => θ ε (g i j ^ 2 ^ 1)) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hθ, h₀₀, h₀₁, h₁₀, h₁₁, coeff_one, hm, ← pow_mul, coeff_X_pow]
    exact (congrArg (Matrix.mulVec · x) h₂).trans (Matrix.zero_mulVec _)
  · intro h₁
    have h₂ := congrFun ((dualAction_ofMatrix (isComatrix_squares hg).2.1 _ _).symm.trans h₁) 0
    rw [Matrix.mulVec_single_one] at h₂
    simp [hθ, symSquare, Matrix.col, h₀₀, h₀₁] at h₂
    exact one_ne_zero h₂
  · have h₁ := (Ext.mapExactFunctor_comp (restrictRep θ) (shortExact_divSquare hg h).extClass
      (shortExact_symSquare hg h).extClass rfl).symm.trans h₀
    rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass] at h₁
    exact h₁

omit [CharP k 2] in
/-- A primitive function `a` gives a representation of `𝔾_a` by the matrix `[[1, a], [0, 1]]`. -/
theorem isComatrix_unipotent {a : k[X]} (h : comul a = a ⊗ₜ[k] (1 : k[X]) + (1 : k[X]) ⊗ₜ[k] a)
    (h' : counit (R := k) a = 0) :
    FDComod.IsComatrix (k := k) ![![1, a], ![0, 1]] := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [h, Algebra.TensorProduct.one_def, add_comm]
  · fin_cases i <;> fin_cases j <;> simp [h']

/-- **An example of a universal class**: the class of the squares for `GL_2` in characteristic
two. -/
theorem isUniversalClass_squareClass (hg : IsGeneralLinear k g) :
    IsUniversalClass 2 0 hg (squareClass hg.1) := by
  have hc := isComatrix_unipotent (ga_comul_X k) (ga_counit_X k)
  obtain ⟨f, hf, -⟩ := hg.2 k[X] (HopfAlgebra.GeneralLinearQuotient.comatrixUnit hc)
  let π : O →ₐc[k] k[X] := BialgHom.ofAlgHom f
    (hg.algHom_ext fun i j => (congrArg (Bialgebra.counitAlgHom k k[X]) (hf i j)).trans
      ((hc.2 i j).trans (hg.1.2 i j).symm))
    (hg.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hg.1.1, map_sum]
      refine Eq.trans ?_ ((hc.1 i j).symm.trans
        (congrArg (Bialgebra.comulAlgHom k k[X]) (hf i j)).symm)
      exact Finset.sum_congr rfl fun l _ => congrArg₂ (· ⊗ₜ[k] ·) (hf i l) (hf l j))
  have hI : frobeniusKernelIdeal k O 2 1 ≤ (Ideal.span {(X : k[X]) ^ 2}).comap π := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h₀ : (π y).coeff 0 = 0 := by
      rw [coeff_zero_eq_aeval_zero]
      exact (LinearMap.congr_fun (CoalgHomClass.counit_comp π) y).trans hy
    rw [SetLike.mem_coe, Ideal.mem_comap, map_pow]
    exact Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd (X_dvd_iff.2 h₀) 2)
  obtain ⟨χ, hχ⟩ := exists_frobeniusKernelHom_comp_eq (p := 2) (r := 1)
    (θ := (dualMap (π : O →ₗc[k] k[X])).comp (coeffHom k one_ne_zero)) fun x y hy => by
      refine (coeffHom_apply k one_ne_zero x (π y)).trans ?_
      have h := X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (hI hy))
      rw [h 0 two_pos, h 1 one_lt_two, mul_zero, mul_zero, add_zero]
  exact fun h => mapExactFunctor_squareClass_ne_zero hg.1 π one_ne_zero
    (fun i j => by rw [pow_one]; exact hf i j) (mapExactFunctor_eq_zero_of_comp hχ h)

/-- In characteristic two `GL_2` has universal classes of degree two. -/
theorem exists_isUniversalClass (k : Type) [Field k] [CharP k 2] :
    ∃ (hg : IsGeneralLinear k (HopfAlgebra.GeneralLinearQuotient.entry k 2)) (e : _),
      IsUniversalClass 2 0 hg e :=
  ⟨isGeneralLinear_entry k 2, _, isUniversalClass_squareClass _⟩

/-- The matrices `[[1, x²], [0, 1]]` give a representation of `𝔾_a` in characteristic two. -/
theorem isComatrix_sq : FDComod.IsComatrix (k := k) ![![1, (X : k[X]) ^ 2], ![0, 1]] := by
  refine isComatrix_unipotent ?_ (by simp [ga_counit_X])
  have := RingHom.domain_nontrivial (Algebra.TensorProduct.lmul' k (S := k[X])).toRingHom
  have := charP_of_injective_algebraMap' k (A := k[X] ⊗[k] k[X]) 2
  rw [Bialgebra.comul_pow, ga_comul_X, CharTwo.add_sq]
  simp

/-- For `𝔾_a` with the matrices `[[1, x²], [0, 1]]` the class of the squares is not zero, but it
vanishes on the first Frobenius kernel. -/
theorem squareClass_ne_zero_and_mapExactFunctor_eq_zero :
    squareClass isComatrix_sq (k := k) ≠ 0 ∧ (squareClass isComatrix_sq).mapExactFunctor
      (restrictRep (frobeniusKernelHom k k[X] 2 1)) = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine mapExactFunctor_squareClass_ne_zero isComatrix_sq (BialgHom.id k k[X]) two_ne_zero
      (fun i j => rfl) ?_
    rw [h, Ext.mapExactFunctor_zero]
  · have hX : Ideal.Quotient.mk (frobeniusKernelIdeal k k[X] 2 1) (X : k[X]) ^ 2 = 0 := by
      have h := mk_pow_eq (k := k) 2 1 (X : k[X])
      rwa [ga_counit_X, pow_one, zero_pow two_ne_zero, map_zero] at h
    have h : IsTrivialOn (frobeniusKernelHom k k[X] 2 1)
        (FDComod.ofMatrix _ (isComatrix_squares (isComatrix_sq (k := k))).2.1).toComod :=
      (isTrivialOn_ofMatrix_iff 2 1 _).2 fun i j => by
        fin_cases i <;> fin_cases j <;> simp [symSquare, hX]
    refine (Ext.mapExactFunctor_comp _ (shortExact_divSquare isComatrix_sq _).extClass
      (shortExact_symSquare isComatrix_sq _).extClass rfl).trans ?_
    rw [mapExactFunctor_extClass_eq_zero (shortExact_symSquare isComatrix_sq _) h, Ext.comp_zero]
    rfl

end Squares

end Published5

end
