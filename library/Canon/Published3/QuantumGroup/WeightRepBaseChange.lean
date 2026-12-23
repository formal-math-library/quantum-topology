/-
Extension of scalars for weight representations of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.QuantumGroup.WeightRep
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-!
# Extension of scalars for weight representations

Let `l` be a commutative algebra over `k`.  A weight representation `M` of a quantum group over `k`
at the unit `q` becomes the weight representation `l ⊗ M` over `l` at the image of `q`, with the
weight spaces `l ⊗ M_x`.

## Main definitions

* `Published3.QuantumGroup.WeightRep.baseChange l M`: the weight representation `l ⊗ M`.
* `Published3.QuantumGroup.WeightRep.extendScalars l`: the functor `M ↦ l ⊗ M`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

variable (l : Type u) [CommRing l] [Algebra k l]

section Lemmas

variable {l} {V : Type*} [AddCommGroup V] [Module k V]

/-- The extension of scalars of a submodule `p` lies in a submodule that contains the vectors
`1 ⊗ v` with `v` in `p`. -/
theorem baseChange_le {p : Submodule k V} {s : Submodule l (l ⊗[k] V)}
    (hp : ∀ v ∈ p, (1 : l) ⊗ₜ[k] v ∈ s) : p.baseChange l ≤ s := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact hp v hv

/-- Extension of scalars carries the quantum Serre elements of endomorphisms at `v` to those at the
image of `v`. -/
theorem qSerre_baseChange (v : kˣ) (n : ℕ) (x y : Module.End k V) :
    qSerre l (Units.map (algebraMap k l : k →* l) v) n (x.baseChange l) (y.baseChange l) =
      (qSerre k v n x y).baseChange l := by
  have h := map_sum (LinearMap.baseChangeHom k l V V)
    (fun j => ((-1 : k) ^ j * qBinomial v n j) • (x ^ (n - j) * y * x ^ j)) (Finset.range (n + 1))
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h.symm
  rw [← map_qBinomial, map_smul, ← algebraMap_smul l ((-1 : k) ^ j * qBinomial v n j), map_mul,
    map_pow, map_neg, map_one, LinearMap.baseChangeHom_apply, LinearMap.baseChange_mul,
    LinearMap.baseChange_mul, LinearMap.baseChange_pow, LinearMap.baseChange_pow]

variable (l) (M : WeightRep D k q)

/-- The operators `1 ⊗ E_i` raise the weight by `α i`. -/
theorem baseChange_E_mem (i : I) (x : X) (v : l ⊗[k] M.V) (hv : v ∈ (M.weight x).baseChange l) :
    (M.E i).baseChange l v ∈ (M.weight (x + α i)).baseChange l :=
  baseChange_le (s := ((M.weight (x + α i)).baseChange l).comap ((M.E i).baseChange l))
    (fun w hw => Submodule.tmul_mem_baseChange_of_mem _ (M.E_mem i x w hw)) hv

/-- The operators `1 ⊗ F_i` lower the weight by `α i`. -/
theorem baseChange_F_mem (i : I) (x : X) (v : l ⊗[k] M.V) (hv : v ∈ (M.weight x).baseChange l) :
    (M.F i).baseChange l v ∈ (M.weight (x - α i)).baseChange l :=
  baseChange_le (s := ((M.weight (x - α i)).baseChange l).comap ((M.F i).baseChange l))
    (fun w hw => Submodule.tmul_mem_baseChange_of_mem _ (M.F_mem i x w hw)) hv

/-- The commutator of `1 ⊗ E_i` and `1 ⊗ F_i` on the vectors of weight `x`. -/
theorem baseChange_lie_self (i : I) (x : X) (v : l ⊗[k] M.V)
    (hv : v ∈ (M.weight x).baseChange l) :
    (M.E i).baseChange l ((M.F i).baseChange l v) - (M.F i).baseChange l ((M.E i).baseChange l v) =
      qInt (Units.map (algebraMap k l : k →* l) q ^ C.d i) (h i x) • v := by
  refine baseChange_le (s := LinearMap.eqLocus
    ((M.E i).baseChange l * (M.F i).baseChange l - (M.F i).baseChange l * (M.E i).baseChange l)
    (qInt (Units.map (algebraMap k l : k →* l) q ^ C.d i) (h i x) • 1)) (fun w hw => ?_) hv
  have h₁ : qInt (Units.map (algebraMap k l : k →* l) q ^ C.d i) (h i x) =
      algebraMap k l (qInt (q ^ C.d i) (h i x)) := by
    rw [map_qInt, map_pow]
  rw [LinearMap.mem_eqLocus, h₁, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub, M.lie_self i x w hw,
    TensorProduct.tmul_smul, LinearMap.smul_apply, Module.End.one_apply, algebraMap_smul]

variable {M} {N : WeightRep D k q} (f : M ⟶ N)

/-- The extension of scalars of a morphism commutes with the operators `1 ⊗ E_i`. -/
theorem baseChange_comp_E (i : I) :
    f.1.baseChange l ∘ₗ (M.E i).baseChange l = (N.E i).baseChange l ∘ₗ f.1.baseChange l := by
  rw [← LinearMap.baseChange_comp, f.2.1, LinearMap.baseChange_comp]

/-- The extension of scalars of a morphism commutes with the operators `1 ⊗ F_i`. -/
theorem baseChange_comp_F (i : I) :
    f.1.baseChange l ∘ₗ (M.F i).baseChange l = (N.F i).baseChange l ∘ₗ f.1.baseChange l := by
  rw [← LinearMap.baseChange_comp, f.2.2.1, LinearMap.baseChange_comp]

/-- The extension of scalars of a morphism preserves the weights. -/
theorem baseChange_hom_mem (x : X) (v : l ⊗[k] M.V) (hv : v ∈ (M.weight x).baseChange l) :
    f.1.baseChange l v ∈ (N.weight x).baseChange l :=
  baseChange_le (s := ((N.weight x).baseChange l).comap (f.1.baseChange l))
    (fun w hw => Submodule.tmul_mem_baseChange_of_mem _ (f.2.2.2 x w hw)) hv

end Lemmas

/-- **Extension of scalars** of a weight representation `M` over `k` at the unit `q` to a
commutative `k`-algebra `l`: the `l`-module `l ⊗ M`, with the operators `1 ⊗ E_i` and `1 ⊗ F_i` and
the weight spaces `l ⊗ M_x`.  It is a weight representation over `l` at the image of `q` in `l`.

See more: andersen-jantzen-soergel p.32
Convention: for weight modules at a unit `q`, which goes to its image in `l`; the source has the graded modules over a finite-dimensional quantum group, with coefficients in algebras over its torus part. -/
def baseChange (M : WeightRep D k q) :
    WeightRep D l (Units.map (algebraMap k l : k →* l) q) where
  V := l ⊗[k] M.V
  weight x := (M.weight x).baseChange l
  iSupIndep_weight := by
    classical exact (M.isInternal.baseChange (S := l)).submodule_iSupIndep
  iSup_weight := by
    classical exact (M.isInternal.baseChange (S := l)).submodule_iSup_eq_top
  E i := (M.E i).baseChange l
  F i := (M.F i).baseChange l
  E_mem := M.baseChange_E_mem l
  F_mem := M.baseChange_F_mem l
  lie_self := M.baseChange_lie_self l
  lie_of_ne i j hij := by
    rw [← LinearMap.baseChange_mul, M.lie_of_ne i j hij, LinearMap.baseChange_mul]
  serre_E i j hij := by
    rw [← map_pow, qSerre_baseChange, M.serre_E i j hij, LinearMap.baseChange_zero]
  serre_F i j hij := by
    rw [← map_pow, qSerre_baseChange, M.serre_F i j hij, LinearMap.baseChange_zero]

/-- **Extension of scalars** of weight representations from `k` to a commutative `k`-algebra `l`, as
a functor: it sends `M` to `l ⊗ M` and a morphism `f` to `1 ⊗ f`.

See more: andersen-jantzen-soergel p.32
Convention: for weight modules at a unit `q`, which goes to its image in `l`; the source has the graded modules over a finite-dimensional quantum group, with coefficients in algebras over its torus part. -/
def extendScalars :
    WeightRep D k q ⥤ WeightRep D l (Units.map (algebraMap k l : k →* l) q) where
  obj M := M.baseChange l
  map f := ⟨f.1.baseChange l, baseChange_comp_E l f, baseChange_comp_F l f, baseChange_hom_mem l f⟩
  map_id _ := hom_ext LinearMap.baseChange_id
  map_comp f g := hom_ext (LinearMap.baseChange_comp f.1 g.1)

end WeightRep

end Published3.QuantumGroup

end
