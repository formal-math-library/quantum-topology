import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod

noncomputable section

variable (R : Type*) [CommRing R] {E : Type*} [AddCommGroup E]

structure QuadraticPair where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [free : Module.Free ℤ carrier]
  [finite : Module.Finite ℤ carrier]
  form : LinearMap.BilinForm ℤ carrier
  skew : ∀ x y, form x y = -form y x
attribute [instance] QuadraticPair.addCommGroup QuadraticPair.free QuadraticPair.finite
def QuadraticPair.Hom (P Q : QuadraticPair) : Type :=
  {f : P.carrier →ₗ[ℤ] Q.carrier // ∀ x y, Q.form (f x) (f y) = P.form x y}
def QuadraticPair.sum (P Q : QuadraticPair) : QuadraticPair where
  carrier := P.carrier × Q.carrier
  form := P.form.compl₁₂ (LinearMap.fst ℤ _ _) (LinearMap.fst ℤ _ _) +
    Q.form.compl₁₂ (LinearMap.snd ℤ _ _) (LinearMap.snd ℤ _ _)
  skew x y := by
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply, P.skew x.1,
      LinearMap.snd_apply, Q.skew x.2, neg_add_rev, add_comm]
namespace QuadraticPair
open CategoryTheory MonoidalCategory
instance instCategory : Category QuadraticPair where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun x y => (g.2 _ _).trans (f.2 x y)⟩

@[ext] theorem hom_ext {P Q : QuadraticPair} {f g : P ⟶ Q} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (LinearMap.ext h)

def zero : QuadraticPair where
  carrier := PUnit
  form := 0
  skew _ _ := rfl
def isoMk {P Q : QuadraticPair} (e : P.carrier ≃ₗ[ℤ] Q.carrier)
    (he : ∀ x y, Q.form (e x) (e y) = P.form x y) : P ≅ Q where
  hom := ⟨e, he⟩
  inv := ⟨e.symm, fun x y => by
    have h := he (e.symm x) (e.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h; exact h.symm⟩
  hom_inv_id := by ext; exact e.symm_apply_apply _
  inv_hom_id := by ext; exact e.apply_symm_apply _
instance instMonoidalCategoryStruct : MonoidalCategoryStruct QuadraticPair where
  tensorObj := sum
  whiskerLeft P _ _ f := ⟨LinearMap.prodMap LinearMap.id f.1, fun x y =>
    congrArg (P.form x.1 y.1 + ·) (f.2 x.2 y.2)⟩
  whiskerRight f P := ⟨LinearMap.prodMap f.1 LinearMap.id, fun x y =>
    congrArg (· + P.form x.2 y.2) (f.2 x.1 y.1)⟩
  tensorHom f g := ⟨LinearMap.prodMap f.1 g.1, fun x y =>
    congrArg₂ (· + ·) (f.2 x.1 y.1) (g.2 x.2 y.2)⟩
  tensorUnit := zero
  associator _ _ _ := isoMk (LinearEquiv.prodAssoc ℤ _ _ _) fun _ _ => (add_assoc _ _ _).symm
  leftUnitor _ := haveI : Unique zero.carrier := inferInstanceAs (Unique PUnit)
    isoMk LinearEquiv.uniqueProd fun _ _ => (zero_add _).symm
  rightUnitor _ := haveI : Unique zero.carrier := inferInstanceAs (Unique PUnit)
    isoMk LinearEquiv.prodUnique fun _ _ => (add_zero _).symm
instance instMonoidalCategory : MonoidalCategory QuadraticPair where
instance instSymmetricCategory : SymmetricCategory QuadraticPair where
  braiding _ _ := isoMk (LinearEquiv.prodComm ℤ _ _) fun _ _ => add_comm _ _
end QuadraticPair
def LinearMap.BilinForm.leftKernelMod (B : LinearMap.BilinForm ℤ E) (N : ℕ) : AddSubgroup E :=
  ⨅ e', ((Int.castAddHom (ZMod N)).comp (B.flip e').toAddMonoidHom).ker
abbrev LinearMap.BilinForm.QuantumTorus (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :=
  RingQuot fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)
namespace LinearMap.BilinForm.QuantumTorus
def monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a : E) : QuantumTorus R ω B :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R a)
variable {R} {F : Type*} [AddCommGroup F] {ω ω' : Rˣ} {B : LinearMap.BilinForm ℤ E}
  {B' : LinearMap.BilinForm ℤ F}
def map (f : E →+ F) (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) :
    QuantumTorus R ω B →ₐ[R] QuantumTorus R ω' B' :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => monomial R ω' B' (f a), by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, map_add, ← hf, monomial]
      rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
      exact RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, rfl, rfl⟩)
    · simp only [FreeAlgebra.lift_ι_apply, map_zero, map_one, monomial]
      exact Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)⟩
variable (ω B) in
def frobenius (N : ℕ) : QuantumTorus R (ω ^ ((N : ℤ) ^ 2)) B →ₐ[R] QuantumTorus R ω B :=
  map (AddMonoidHom.mk' (fun a => N • a) fun a b => smul_add N a b) fun a b => by
    rw [← zpow_mul]; congr 1; change B (N • a) (N • b) = _
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]; ring
variable (ω B) in
def frobeniusOfOrder (h : ∀ a b, ω ^ ((orderOf (ω ^ 2) : ℤ) ^ 2 * B a b) = 1) :
    QuantumTorus R 1 B →ₐ[R] QuantumTorus R ω B :=
  map (AddMonoidHom.mk' (fun a => orderOf (ω ^ 2) • a) fun a b => smul_add _ a b) fun a b => by
    rw [one_zpow, ← h a b]; congr 1
    change B (orderOf (ω ^ 2) • a) (orderOf (ω ^ 2) • b) = _
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]; ring
end LinearMap.BilinForm.QuantumTorus
def AddMonoidAlgebra.poissonBracket (B : LinearMap.BilinForm ℤ E) :
    AddMonoidAlgebra R E →ₗ[R] AddMonoidAlgebra R E →ₗ[R] AddMonoidAlgebra R E :=
  (basis E R).constr R fun x => (basis E R).constr R fun y => single (x + y) (2 * B x y : R)
structure CombinatorialTriangulation where
  Edge : Type
  Face : Type
  [fintypeEdge : Fintype Edge]
  [decidableEqEdge : DecidableEq Edge]
  [fintypeFace : Fintype Face]
  side : Face → Fin 3 → Edge
  card_side : ∀ e, Nat.card {p : Face × Fin 3 // side p.1 p.2 = e} ∈ [1, 2]
attribute [instance] CombinatorialTriangulation.fintypeEdge
  CombinatorialTriangulation.decidableEqEdge CombinatorialTriangulation.fintypeFace
namespace CombinatorialTriangulation
variable (Δ Δ' : CombinatorialTriangulation)
def balancedMaps : Submodule ℤ (Δ.Edge → ℤ) where
  carrier := {k | ∀ T, Even (k (Δ.side T 0) + k (Δ.side T 1) + k (Δ.side T 2))}
  add_mem' {k l} hk hl T := by
    obtain ⟨r, hr⟩ := hk T; obtain ⟨s, hs⟩ := hl T
    exact ⟨r + s, by simp only [Pi.add_apply]; omega⟩
  zero_mem' _ := ⟨0, rfl⟩
  smul_mem' c k hk T := by
    convert (hk T).mul_left c using 1; simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- The Weil–Petersson form of a triangulation: the integer bilinear form on the maps from the
edges to `ℤ` whose value on `k` and `l` is the sum over all pairs of edges `e`, `e'` of
`k e * l e' * (a e e' - a e' e)`, where `a e e'` is the number of faces in which the side `e'`
follows the side `e`.

See more: korinman-stated-skein-survey p.18
See more: korinman-unicity-reduced-stated p.7
Convention: the sides `side T 0`, `side T 1`, `side T 2` of a face are listed counter-clockwise, so one passes from `side T i` to `side T (i + 1)` in the counter-clockwise direction in `T`; the form is given on all maps from the edges to `ℤ`, and the source's form is its restriction to the balanced maps. -/
def weilPetersson : LinearMap.BilinForm ℤ (Δ.Edge → ℤ) :=
  ∑ T, ∑ i : Fin 3,
    ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj (Δ.side T i)) (LinearMap.proj (Δ.side T (i + 1))) -
      (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj (Δ.side T (i + 1))) (LinearMap.proj (Δ.side T i)))
abbrev BalancedChekhovFock (ω : Rˣ) :=
  LinearMap.BilinForm.QuantumTorus R ω
    (Δ.weilPetersson.compl₁₂ Δ.balancedMaps.subtype Δ.balancedMaps.subtype)
def balancedMonomial (ω : Rˣ) (k : Δ.balancedMaps) : Δ.BalancedChekhovFock R ω :=
  LinearMap.BilinForm.QuantumTorus.monomial R ω _ k
def edgeBalanced (e : Δ.Edge) : Δ.balancedMaps :=
  ⟨Pi.single e 2, fun T => by simp only [Pi.single_apply]; split_ifs <;> decide⟩
def edgeGenerator (ω : Rˣ) (e : Δ.Edge) : Δ.BalancedChekhovFock R ω :=
  Δ.balancedMonomial R ω (Δ.edgeBalanced e)
def gradingGroup : AddSubgroup (Δ.Edge → ZMod 2) :=
  ⨅ T, (∑ i : Fin 3, Pi.evalAddMonoidHom (fun _ : Δ.Edge => ZMod 2) (Δ.side T i)).ker
def edgeClass (e : Δ.Edge) : Δ.gradingGroup →+ ZMod 2 :=
  (Pi.evalAddMonoidHom _ e).comp Δ.gradingGroup.subtype
def gradingClass : Δ.balancedMaps →+ Δ.gradingGroup :=
  AddMonoidHom.mk' (fun k => ⟨fun e => (k.1 e : ZMod 2), by
    rw [gradingGroup, AddSubgroup.mem_iInf]; intro T
    have h := (ZMod.intCast_eq_zero_iff_even).2 (k.2 T)
    push_cast at h
    simpa only [Fin.sum_univ_three, AddMonoidHom.mem_ker, AddMonoidHom.add_apply,
      Pi.evalAddMonoidHom_apply] using h⟩) fun k l =>
      Subtype.ext <| funext fun e => by
        simp only [Submodule.coe_add, Pi.add_apply, Int.cast_add, AddMemClass.mk_add_mk]
def gradedPiece (ω : Rˣ) (χ : Δ.gradingGroup) : Submodule R (Δ.BalancedChekhovFock R ω) :=
  Submodule.span R (Δ.balancedMonomial R ω '' {k | Δ.gradingClass k = χ})
structure Gluing (a b : Δ.Edge) where
  a_ne_b : a ≠ b
  card_eq_one : ∀ e ∈ [a, b], Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 1
  edgeMap : Δ.Edge → Δ'.Edge
  faceEquiv : Δ.Face ≃ Δ'.Face
  side_faceEquiv : ∀ T i, Δ'.side (faceEquiv T) i = edgeMap (Δ.side T i)
  edgeMap_eq_iff : ∀ e e', edgeMap e = edgeMap e' ↔ e = e' ∨ (e = a ∧ e' = b) ∨ (e = b ∧ e' = a)
variable {Δ Δ'} {a b : Δ.Edge} (ω : Rˣ) in
def Gluing.theta (g : Δ.Gluing Δ' a b) :
    Δ'.BalancedChekhovFock R ω →ₐ[R] Δ.BalancedChekhovFock R ω :=
  LinearMap.BilinForm.QuantumTorus.map (AddMonoidHom.mk' (fun k => ⟨k.1 ∘ g.edgeMap, fun T => by
    simpa only [Function.comp_apply, ← g.side_faceEquiv] using k.2 (g.faceEquiv T)⟩) fun _ _ => rfl)
    fun k l => congrArg _ <| by
      simp only [weilPetersson, Finset.sum_sub_distrib, AddMonoidHom.mk'_apply,
        LinearMap.compl₁₂_apply, Submodule.subtype_apply, LinearMap.sub_apply, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.coe_proj, Function.eval, Function.comp_apply,
        LinearMap.mul_apply_apply]
      congr 1 <;> exact Fintype.sum_equiv g.faceEquiv _ _ fun T => by
        simp only [← g.side_faceEquiv]
end CombinatorialTriangulation
