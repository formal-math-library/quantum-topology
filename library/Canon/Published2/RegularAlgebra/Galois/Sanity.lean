import Canon.Lemmas.Links2.RegularAlgebra.Galois
import Canon.Published2.RegularAlgebra.Galois

/-!
# Tests for restriction to the graphs of right translations

On functions of two variables the maps are the restriction to the pairs `(x, x g)` and the extension
by zero.  Restriction is linear over the functions of the first variable, restriction after
extension is the identity on one graph and zero between different ones, and extension after
restriction is the multiplication by the indicator function of the graph.
-/

namespace Published2.RegularAlgebra.GaloisTest

universe u

open CategoryTheory MonoidalCategory TensorProduct

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The function of two variables that an element of the tensor square stands for. -/
noncomputable def toFunction : (G → k) ⊗[k] (G → k) →ₗ[k] G → G → k :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b x y => a x * b y)
    (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [mul_assoc])
    (fun _ _ _ => by ext; simp [mul_add]) (fun _ _ _ => by ext; simp [mul_left_comm]))

/-- Restriction to a graph is the restriction of functions of two variables. -/
theorem restrict_eq (g : G) (t : (G → k) ⊗[k] (G → k)) (x : G) :
    (restrict k G g).hom t x = toFunction k G t x (x * g) := by
  induction t with
  | zero => simp only [map_zero]; rfl
  | tmul a b => rfl
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]

/-- Extension from a graph is the extension by zero of functions of two variables. -/
theorem toFunction_extend [Fintype G] [DecidableEq G] (g : G) (a : G → k) (x y : G) :
    toFunction k G ((extend k G g).hom a) x y = if y = x * g then a x else 0 := by
  simp only [extend, toFunction, Rep.hom_ofHom]
  simp [Pi.single_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp

/-- Restriction is linear over the functions of the first variable. -/
theorem restrict_mul (g : G) (a b c : G → k) :
    (restrict k G g).hom ((a * b) ⊗ₜ[k] c) = a * (restrict k G g).hom (b ⊗ₜ[k] c) :=
  funext fun _ => mul_assoc _ _ _

/-- A function extended from a graph and restricted to it again is the function itself, and its
restriction to another graph is zero. -/
theorem restrict_extend [Fintype G] [DecidableEq G] (g h : G) (a : G → k) :
    (restrict k G h).hom ((extend k G g).hom a) = if g = h then a else 0 := by
  have := congrArg (fun f => f.hom a) (extend_restrict k G g h)
  refine this.trans ?_
  by_cases hgh : g = h <;> simp [hgh]

end Published2.RegularAlgebra.GaloisTest
