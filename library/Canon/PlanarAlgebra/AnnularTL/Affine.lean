import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The affine Temperley–Lieb algebra

The affine Temperley–Lieb algebra on `n` points has the annular diagrams from `n` to `n` points,
up to isotopy fixing both circles pointwise, as a basis; whole turns of a circle are not divided
out, so for positive `n` it is infinite-dimensional also among the diagrams without closed
curves. It acts on each space of a representation of the annular category, in which whole turns
act trivially.

## Main definitions

* `AnnularTL.AffineTL δ n`: the algebra at loop value `δ`.
* `AnnularTL.AffineTL.basisDiagram`: the basis element of a diagram.
* `AnnularTL.AffineTL.Carrier.instStarRing`: for a real loop value, the involution reflecting the
  diagrams and conjugating the coefficients.
* `AnnularTL.HilbertRep.affineRep`: the action on a space of a representation of the unshaded
  category.
-/

universe u

namespace AnnularTL

namespace AffineTL

/-- The space of the affine Temperley–Lieb algebra: the combinations of the annular diagrams from
`n` to `n` points. -/
def Carrier (_δ : ℂ) (n : ℕ) : Type :=
  Diagram n n →₀ ℂ

namespace Carrier

variable {δ : ℂ} {n : ℕ}

/-- The additive group of combinations of diagrams. -/
noncomputable instance instAddCommGroup : AddCommGroup (Carrier δ n) :=
  inferInstanceAs (AddCommGroup (Diagram n n →₀ ℂ))

/-- The complex vector space of combinations of diagrams. -/
noncomputable instance instModule : Module ℂ (Carrier δ n) :=
  inferInstanceAs (Module ℂ (Diagram n n →₀ ℂ))

/-- A diagram as a combination of diagrams. -/
noncomputable def basis (δ : ℂ) (a : Diagram n n) : Carrier δ n :=
  Finsupp.single a 1

/-- The product of a diagram with a combination, extended linearly in the diagram. -/
noncomputable def mulMap : Carrier δ n →ₗ[ℂ] Carrier δ n →ₗ[ℂ] Carrier δ n :=
  Finsupp.linearCombination ℂ fun a : Diagram n n =>
    Finsupp.linearCombination ℂ fun b : Diagram n n => δ ^ a.circles b • basis δ (a.comp b)

/-- The product of the algebra. -/
noncomputable instance instMul : Mul (Carrier δ n) :=
  ⟨fun x y => mulMap x y⟩

/-- The unit is the radial diagram. -/
noncomputable instance instOne : One (Carrier δ n) :=
  ⟨basis δ (Diagram.id n)⟩

theorem one_eq : (1 : Carrier δ n) = basis δ (Diagram.id n) :=
  rfl

theorem mulMap_basis (a : Diagram n n) :
    mulMap (basis δ a) =
      Finsupp.linearCombination ℂ fun b : Diagram n n =>
        δ ^ a.circles b • basis δ (a.comp b) :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) a).trans (one_smul ℂ _)

theorem basis_mul (a b : Diagram n n) :
    basis δ a * basis δ b = δ ^ a.circles b • basis δ (a.comp b) := by
  show mulMap (basis δ a) (basis δ b) = _
  rw [mulMap_basis]
  exact (Finsupp.linearCombination_single ℂ (1 : ℂ) b).trans (one_smul ℂ _)

/-- Combinations of diagrams are built from the basis elements. -/
theorem induction {P : Carrier δ n → Prop} (x : Carrier δ n) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hbasis : ∀ (c : ℂ) a, P (c • basis δ a)) :
    P x :=
  Finsupp.induction_linear (motive := P) x h0 hadd fun a c => by
    have h := hbasis c a
    rwa [show (c • basis δ a : Carrier δ n) = Finsupp.single a c from
      (Finsupp.smul_single c a (1 : ℂ)).trans (by rw [smul_eq_mul, mul_one])] at h

theorem mul_assoc' (x y w : Carrier δ n) : x * y * w = x * (y * w) := by
  show mulMap (mulMap x y) w = mulMap x (mulMap y w)
  induction x using induction with
  | h0 => simp
  | hadd x x' hx hx' => simp [hx, hx']
  | hbasis r a =>
    simp only [map_smul, LinearMap.smul_apply]
    refine congrArg (r • ·) ?_
    induction y using induction with
    | h0 => simp
    | hadd y y' hy hy' => simp [hy, hy']
    | hbasis s b =>
      simp only [map_smul, LinearMap.smul_apply]
      refine congrArg (s • ·) ?_
      induction w using induction with
      | h0 => simp
      | hadd w w' hw hw' => simp [hw, hw']
      | hbasis t c =>
        simp only [map_smul]
        refine congrArg (t • ·) ?_
        have h : ∀ a b : Diagram n n, mulMap (basis δ a) (basis δ b) =
            δ ^ a.circles b • basis δ (a.comp b) := basis_mul
        simp only [h, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, Diagram.circles_assoc,
          Diagram.comp_assoc]

theorem one_mul' (x : Carrier δ n) : 1 * x = x := by
  show mulMap (basis δ (Diagram.id n)) x = x
  induction x using induction with
  | h0 => simp
  | hadd x x' hx hx' => simp [hx, hx']
  | hbasis r a =>
    rw [map_smul, show mulMap (basis δ (Diagram.id n)) (basis δ a) = _ from
      basis_mul _ _, Diagram.id_comp, Diagram.circles_id_left, pow_zero, one_smul]

theorem mul_one' (x : Carrier δ n) : x * 1 = x := by
  show mulMap x (basis δ (Diagram.id n)) = x
  induction x using induction with
  | h0 => simp
  | hadd x x' hx hx' => simp [hx, hx']
  | hbasis r a =>
    rw [map_smul, LinearMap.smul_apply,
      show mulMap (basis δ a) (basis δ (Diagram.id n)) = _ from basis_mul _ _,
      Diagram.comp_id, Diagram.circles_id_right, pow_zero, one_smul]

/-- Combinations of diagrams form a ring. -/
noncomputable instance instRing : Ring (Carrier δ n) :=
  { instAddCommGroup, instMul, instOne with
    left_distrib := fun x y w => map_add (mulMap x) y w
    right_distrib := fun x y w => congrArg (fun f : _ →ₗ[ℂ] _ => f w) (map_add mulMap x y)
    zero_mul := fun x => congrArg (fun f : _ →ₗ[ℂ] _ => f x) (map_zero mulMap)
    mul_zero := fun x => map_zero (mulMap x)
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one' }

/-- The ring of combinations of diagrams is a complex algebra. -/
noncomputable instance instAlgebra : Algebra ℂ (Carrier δ n) :=
  Algebra.ofModule (fun r x y => congrArg (fun f : _ →ₗ[ℂ] _ => f y) (map_smul mulMap r x))
    fun r x y => map_smul (mulMap x) r y

section Star

open scoped ComplexConjugate

variable {δ : ℝ}

/-- For a real loop value, the involution: each diagram is reflected and its coefficient
conjugated. -/
noncomputable instance instStar : Star (Carrier (δ : ℂ) n) :=
  ⟨fun x => Finsupp.mapDomain Diagram.adjoint (Finsupp.mapRange conj (map_zero _) x)⟩

theorem star_add' (x y : Carrier (δ : ℂ) n) : star (x + y) = star x + star y :=
  (congrArg (Finsupp.mapDomain Diagram.adjoint) (Finsupp.mapRange_add (map_add conj) x y)).trans
    Finsupp.mapDomain_add

theorem star_smul_basis (c : ℂ) (a : Diagram n n) :
    star (c • basis (δ : ℂ) a) = conj c • basis (δ : ℂ) a.adjoint := by
  have h : ∀ (e : ℂ) (D : Diagram n n),
      (e • basis (δ : ℂ) D : Carrier (δ : ℂ) n) = Finsupp.single D e := fun e D =>
    (Finsupp.smul_single e D (1 : ℂ)).trans (by rw [smul_eq_mul, mul_one])
  rw [h, h]
  exact (congrArg (Finsupp.mapDomain Diagram.adjoint) Finsupp.mapRange_single).trans
    Finsupp.mapDomain_single

theorem star_zero' : star (0 : Carrier (δ : ℂ) n) = 0 :=
  (congrArg (Finsupp.mapDomain Diagram.adjoint) Finsupp.mapRange_zero).trans
    Finsupp.mapDomain_zero

theorem star_star' (x : Carrier (δ : ℂ) n) : star (star x) = x := by
  induction x using induction with
  | h0 => rw [star_zero', star_zero']
  | hadd x y hx hy => rw [star_add', star_add', hx, hy]
  | hbasis c a => rw [star_smul_basis, star_smul_basis, Complex.conj_conj, Diagram.adjoint_adjoint]

theorem star_mul' (x y : Carrier (δ : ℂ) n) : star (x * y) = star y * star x := by
  induction x using induction with
  | h0 => rw [zero_mul, star_zero', mul_zero]
  | hadd x x' hx hx' => rw [add_mul, star_add', star_add', hx, hx', mul_add]
  | hbasis r a =>
    induction y using induction with
    | h0 => rw [mul_zero, star_zero', zero_mul]
    | hadd y y' hy hy' => rw [mul_add, star_add', star_add', hy, hy', add_mul]
    | hbasis s b =>
      rw [smul_mul_smul_comm, basis_mul, smul_smul, star_smul_basis, star_smul_basis,
        star_smul_basis, smul_mul_smul_comm, basis_mul, smul_smul, Diagram.adjoint_comp,
        Diagram.circles_adjoint, map_mul, map_mul, map_pow, Complex.conj_ofReal,
        mul_comm (conj s)]

/-- For a real loop value the combinations of diagrams form a star ring. -/
noncomputable instance instStarRing : StarRing (Carrier (δ : ℂ) n) where
  star_involutive := star_star'
  star_mul := star_mul'
  star_add := star_add'

/-- The involution is conjugate linear. -/
instance instStarModule : StarModule ℂ (Carrier (δ : ℂ) n) where
  star_smul c x := by
    induction x using induction with
    | h0 => rw [smul_zero, star_zero', smul_zero]
    | hadd x y hx hy => rw [smul_add, star_add', star_add', hx, hy, smul_add]
    | hbasis r a =>
      rw [smul_smul, star_smul_basis, star_smul_basis, smul_smul, map_mul]
      rfl

end Star

end Carrier

end AffineTL

/-- Graham and Lehrer's affine Temperley–Lieb algebra `T^a_n`, also called the Temperley–Lieb
algebra of the annulus: the algebra of endomorphisms of the object `n` in the category of affine
diagrams, or the skein module of the annulus with `n` end points on each circle under gluing of
annuli. A basis is given by all the diagrams from `n` to `n` points up to isotopy rel boundary, so
the rotation by one point and all of its powers, whole turns included, are distinct basis
elements, and the algebra is infinite-dimensional for `n ≠ 0`; the product is
`a * b = δ ^ c • (a ∘ b)`, the inner diagram being `b` and `c` the number of circles bounding
discs that are deleted. For real `δ` reflection makes it a star algebra (`Carrier.instStarRing`).
It is larger than Jones's annular algebra `AT(n, δ)`, whose generators `F_i` are some of its basis
elements.  In the skein reading the basis is that of the crossingless diagrams and the first
factor of a product lies on the outer circle, which is `S¹ × {1}`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1)
See more: przytycki-sikora-skein-algebras-surfaces p.13
See more: przytycki-sikora-skein-algebras-surfaces p.12
Convention: Graham–Lehrer's affine algebra T^a_n, not Jones's smaller AT(n, δ), whose F_i lie in it; a basis element per class rel boundary of diagrams without circles bounding discs, curves round the hole kept (skein basis over ℂ, δ = −A²−A⁻², first factor outer); any n, any complex δ, so * for real δ only. -/
noncomputable abbrev AffineTL (δ : ℂ) (n : ℕ) : AlgCat ℂ :=
  AlgCat.of ℂ (AffineTL.Carrier δ n)

namespace AffineTL

variable {δ : ℂ} {n : ℕ}

/-- The basis element of a diagram. -/
noncomputable def basisDiagram (δ : ℂ) (a : Diagram n n) : AffineTL δ n :=
  Carrier.basis δ a

theorem one_eq : (1 : AffineTL δ n) = basisDiagram δ (Diagram.id n) :=
  rfl

theorem basisDiagram_mul (a b : Diagram n n) :
    basisDiagram δ a * basisDiagram δ b = δ ^ a.circles b • basisDiagram δ (a.comp b) :=
  Carrier.basis_mul a b

/-- The involution reflects a diagram. -/
theorem star_basisDiagram {δ : ℝ} (a : Diagram n n) :
    star (basisDiagram (δ : ℂ) a) = basisDiagram (δ : ℂ) a.adjoint :=
  (congrArg star (one_smul ℂ (basisDiagram (δ : ℂ) a)).symm).trans
    ((Carrier.star_smul_basis 1 a).trans (by rw [map_one, one_smul]; rfl))

/-- Combinations of diagrams are built from the basis elements. -/
theorem induction {P : AffineTL δ n → Prop} (x : AffineTL δ n) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hbasis : ∀ (c : ℂ) a, P (c • basisDiagram δ a)) :
    P x :=
  Carrier.induction x h0 hadd hbasis

end AffineTL

namespace HilbertRep

variable {δ : ℝ}

/-- The value of a Hilbert representation of the unshaded category on combinations of diagrams
from `2m` to `2m` points. -/
noncomputable def affineMap (V : UnshadedRep.{u} δ) (m : ℕ) :
    AffineTL δ (2 * m) →ₗ[ℂ] Module.End ℂ (V.space m) :=
  Finsupp.linearCombination ℂ fun a : Diagram (2 * m) (2 * m) =>
    (V.map (x := m) (y := m) ⟨a, trivial⟩).toLinearMap

theorem affineMap_basisDiagram (V : UnshadedRep.{u} δ) (m : ℕ) (a : Diagram (2 * m) (2 * m)) :
    V.affineMap m (AffineTL.basisDiagram _ a) =
      (V.map (x := m) (y := m) ⟨a, trivial⟩).toLinearMap :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) a).trans (one_smul ℂ _)

theorem affineMap_one (V : UnshadedRep.{u} δ) (m : ℕ) : V.affineMap m 1 = 1 := by
  rw [AffineTL.one_eq, affineMap_basisDiagram, V.map_id m trivial]
  rfl

theorem affineMap_mul (V : UnshadedRep.{u} δ) (m : ℕ) (x y : AffineTL δ (2 * m)) :
    V.affineMap m (x * y) = V.affineMap m x * V.affineMap m y := by
  induction x using AffineTL.induction with
  | h0 => simp
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | hbasis r a =>
    induction y using AffineTL.induction with
    | h0 => simp
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | hbasis s b =>
      rw [smul_mul_smul_comm, AffineTL.basisDiagram_mul, map_smul, map_smul, map_smul, map_smul,
        smul_mul_smul_comm, affineMap_basisDiagram, affineMap_basisDiagram, affineMap_basisDiagram]
      congr 1
      exact (congrArg ContinuousLinearMap.toLinearMap
        (V.map_comp (x := m) (y := m) (z := m) ⟨a, trivial⟩ ⟨b, trivial⟩ trivial)).symm

/-- The action of the affine Temperley–Lieb algebra `T^a_{2m}` of Graham and Lehrer on the space
at the object `m` of a representation of the unshaded category: the algebra map `π_m` sending a
class rel boundary to its class up to whole turns, followed by the representation, so that a basis
diagram acts as its operator.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1) -/
noncomputable def affineRep (V : UnshadedRep.{u} δ) (m : ℕ) :
    AffineTL δ (2 * m) →ₐ[ℂ] Module.End ℂ (V.space m) :=
  AlgHom.ofLinearMap (V.affineMap m) (V.affineMap_one m) (V.affineMap_mul m)

end HilbertRep

end AnnularTL
