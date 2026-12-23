import Canon.Published2.Bianchi
import Canon.Published2.CongruenceSubgroup
import Canon.RepresentationTheory.Smooth.Coefficient
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Congruence subgroups: examples and first properties

The congruence subgroups of the general linear group are described by entries, over power series by
coefficients, and over the integers they restrict to the groups `Γ(N)`. The functorial version gives
them back for the functor `GL_n`, and for the multiplicative group the units congruent to `1`.
-/

namespace Published2.CongruenceSubgroup.Sanity

universe u v

open CategoryTheory Matrix PowerSeries

/-! ### The general linear group -/

section GeneralLinear

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The principal congruence subgroup consists of the matrices that are congruent to the identity
matrix, entry by entry. -/
theorem mem_generalLinear {I : Ideal R} {g : GL n R} :
    g ∈ generalLinear n I ↔ ∀ i j, g i j - (1 : Matrix n n R) i j ∈ I := by
  simp only [← Ideal.Quotient.eq]
  rw [generalLinear, MonoidHom.mem_ker, GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [GeneralLinearGroup.map_apply, Units.val_one, one_apply, one_apply,
    apply_ite (Ideal.Quotient.mk I), map_one, map_zero]

/-- Over power series, the matrices of level `t ^ N` are those that agree with the identity matrix in
all coefficients of degree less than `N`. -/
theorem mem_generalLinear_X_pow {N : ℕ} {g : GL n R⟦X⟧} :
    g ∈ generalLinear n (Ideal.span {(X : R⟦X⟧) ^ N}) ↔
      ∀ i j, ∀ m < N, coeff m (g i j) = coeff m ((1 : Matrix n n R⟦X⟧) i j) := by
  simp only [mem_generalLinear, Ideal.mem_span_singleton, X_pow_dvd_iff, map_sub, sub_eq_zero]

/-- No matrix over power series but the identity is congruent to it to all orders. -/
theorem iInf_generalLinear_X_pow : ⨅ N, generalLinear n (Ideal.span {(X : R⟦X⟧) ^ N}) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ GeneralLinearGroup.ext fun i j ↦ PowerSeries.ext fun m ↦ ?_
  exact mem_generalLinear_X_pow.1 (Subgroup.mem_iInf.1 hg (m + 1)) i j m m.lt_succ_self

/-- A smaller ideal has a smaller congruence subgroup. -/
theorem generalLinear_mono {I J : Ideal R} (h : I ≤ J) : generalLinear n I ≤ generalLinear n J :=
  fun _ hg ↦ mem_generalLinear.2 fun i j ↦ h (mem_generalLinear.1 hg i j)

/-- Congruence subgroups are normal. -/
theorem normal_generalLinear (I : Ideal R) : (generalLinear n I).Normal :=
  MonoidHom.normal_ker _

/-- An upper triangular matrix `(1, x; 0, 1)` has level `I` exactly if `x` lies in `I`. -/
theorem upperRightHom_mem_generalLinear {I : Ideal R} {x : R} :
    GeneralLinearGroup.upperRightHom x ∈ generalLinear (Fin 2) I ↔ x ∈ I := by
  simp [mem_generalLinear, GeneralLinearGroup.upperRightHom, Fin.forall_fin_two]

/-- The scalar matrix `-1` has level `2` over the integers, and not level `3`. -/
theorem neg_one_mem_generalLinear :
    (-1 : GL (Fin 2) ℤ) ∈ generalLinear (Fin 2) (Ideal.span {(2 : ℤ)}) ∧
      (-1 : GL (Fin 2) ℤ) ∉ generalLinear (Fin 2) (Ideal.span {(3 : ℤ)}) := by
  simp [mem_generalLinear, Fin.forall_fin_two, Ideal.mem_span_singleton]

/-- The matrix `(1, 1; 0, 1)` over the integers does not have level `2`, although its determinant
is `1`. -/
theorem upperRightHom_one_notMem_generalLinear :
    GeneralLinearGroup.upperRightHom (1 : ℤ) ∉ generalLinear (Fin 2) (Ideal.span {(2 : ℤ)}) := by
  rw [upperRightHom_mem_generalLinear, Ideal.mem_span_singleton]
  decide

/-- The matrices of level `N` in `SL_2(ℤ)` form the group `Γ(N)` of the theory of modular forms. -/
theorem comap_toGL_generalLinear (N : ℕ) :
    (generalLinear (Fin 2) (Ideal.span {(N : ℤ)})).comap SpecialLinearGroup.toGL =
      CongruenceSubgroup.Gamma N := by
  ext g
  have h : ∀ a : ℤ, ((N : ℤ) ∣ a ↔ (a : ZMod N) = 0) := fun a ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd a N).symm
  simp [mem_generalLinear, Fin.forall_fin_two, Ideal.mem_span_singleton, h, sub_eq_zero, and_assoc]

/-- The matrices of determinant one of level `I` form the principal congruence subgroup of the
special linear group. -/
theorem comap_toGL_generalLinear_eq (I : Ideal R) :
    (generalLinear n I).comap SpecialLinearGroup.toGL =
      Bianchi.principalCongruenceSubgroup n I := by
  ext g
  rw [Subgroup.mem_comap, generalLinear, Bianchi.principalCongruenceSubgroup, MonoidHom.mem_ker,
    MonoidHom.mem_ker, GeneralLinearGroup.ext_iff, SpecialLinearGroup.ext_iff]
  rfl

/-- The library's own version of the principal congruence subgroup is the same subgroup. -/
theorem generalLinear_eq (I : Ideal R) :
    generalLinear n I = GeneralLinearGroup.congruenceSubgroup n I :=
  rfl

end GeneralLinear

/-! ### Groups given by their functor of points -/

section Functor

variable (k : Type u) [CommRing k] (n : Type) [Fintype n] [DecidableEq n]

/-- The functor of points of the general linear group over `k`. -/
def glFunctor : CommAlgCat.{v} k ⥤ GrpCat.{v} where
  obj R := GrpCat.of (GL n R)
  map f := GrpCat.ofHom (GeneralLinearGroup.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor of points of the special linear group over `k`. -/
def slFunctor : CommAlgCat.{v} k ⥤ GrpCat.{v} where
  obj R := GrpCat.of (SpecialLinearGroup n R)
  map f := GrpCat.ofHom (SpecialLinearGroup.map f.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor of points of the multiplicative group over `k`. -/
def unitsFunctor : CommAlgCat.{v} k ⥤ GrpCat.{v} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k} {R : CommAlgCat.{v} k} {I : Ideal R}

/-- For the general linear group, the congruence subgroups are the principal congruence subgroups. -/
theorem ofFunctor_glFunctor : ofFunctor (glFunctor k n) R I = generalLinear n I :=
  rfl

/-- For the special linear group, too, they are the principal congruence subgroups. -/
theorem ofFunctor_slFunctor :
    ofFunctor (slFunctor k n) R I = Bianchi.principalCongruenceSubgroup n I :=
  rfl

/-- In the multiplicative group the congruence subgroup of level `I` consists of the units that are
congruent to `1` modulo `I`. -/
theorem mem_ofFunctor_unitsFunctor {x : Rˣ} :
    x ∈ ofFunctor (unitsFunctor k) R I ↔ (x : R) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_one]
  exact Units.ext_iff

/-- The unit `-1` of the integers has level `2`, and not level `4`. -/
theorem neg_one_mem_ofFunctor :
    (-1 : ℤˣ) ∈ ofFunctor (unitsFunctor ℤ) (.of ℤ ℤ) (Ideal.span {(2 : ℤ)}) ∧
      (-1 : ℤˣ) ∉ ofFunctor (unitsFunctor ℤ) (.of ℤ ℤ) (Ideal.span {(4 : ℤ)}) := by
  rw [mem_ofFunctor_unitsFunctor, mem_ofFunctor_unitsFunctor]
  simp [Ideal.mem_span_singleton]

/-- A homomorphism of groups over `k` respects congruence subgroups. -/
theorem map_mem_ofFunctor {G H : CommAlgCat.{v} k ⥤ GrpCat.{v}} (f : G ⟶ H) {x : G.obj R}
    (hx : x ∈ ofFunctor G R I) : f.app R x ∈ ofFunctor H R I := by
  have h := ConcreteCategory.congr_hom (f.naturality (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))) x
  exact h.symm.trans ((congr_arg (f.app _).hom hx).trans (map_one _))

/-- For a group over the integers, the library's own version of the congruence subgroup is the same
subgroup. -/
theorem ofFunctor_forget (G : CommRingCat.{v} ⥤ GrpCat.{v}) :
    ofFunctor (forget₂ (CommAlgCat.{v} k) CommRingCat ⋙ G) R I =
      G.congruenceSubgroup (CommRingCat.of R) I :=
  rfl

end Functor

end Published2.CongruenceSubgroup.Sanity
