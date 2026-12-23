import Canon.Lemmas.Soergel.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.GradedObject

/-!
# The complex of homomorphisms between two complexes of graded bimodules

## Main definitions

* `Published3.Soergel.homComplex M N`: the graded complex of the homomorphisms of graded bimodules
  from `M` to `N`.
-/

open CategoryTheory

noncomputable section

namespace Published3.Soergel

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The module of the homomorphisms of bimodules from `M` to `N` of internal degree `a` and
homological degree `q`. -/
def homPiece (M N : BimoduleComplex k n) (a q : ℤ) : Submodule k (M.carrier →ₗ[k] N.carrier) where
  carrier := {f | IsBimodHom M N a q f}
  add_mem' := IsBimodHom.add
  zero_mem' := IsBimodHom.zero M N a q
  smul_mem' c _ hf := hf.smul c

/-- The map `f ↦ d f - (-1)^q f d` on the linear maps from `M` to `N`. -/
def supercommutator (M N : BimoduleComplex k n) (q : ℤ) :
    (M.carrier →ₗ[k] N.carrier) →ₗ[k] M.carrier →ₗ[k] N.carrier where
  toFun f := N.d ∘ₗ f - ((q.negOnePow : ℤ) : k) • f ∘ₗ M.d
  map_add' f g := by
    ext
    simp [add_sub_add_comm]
  map_smul' c f := by
    ext
    simp [smul_sub, smul_comm c]

/-- The supercommutator of a homomorphism of bimodules with the differentials is one. -/
theorem isBimodHom_supercommutator {M N : BimoduleComplex k n} {a q : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a q f) :
    IsBimodHom M N a (q + 1) (supercommutator M N q f) :=
  (((IsBimodHom.d N).comp hf).congr_deg (add_zero a) rfl).sub
    (((hf.comp (IsBimodHom.d M)).congr_deg (zero_add a) (add_comm 1 q)).smul _)

/-- The supercommutator with the differentials squares to zero. -/
theorem supercommutator_supercommutator (M N : BimoduleComplex k n) (q : ℤ)
    (f : M.carrier →ₗ[k] N.carrier) :
    supercommutator M N (q + 1) (supercommutator M N q f) = 0 := by
  ext m
  simp [supercommutator, Int.negOnePow_succ, M.d_d_apply, N.d_d_apply]

/-- The **complex of homomorphisms** between two complexes `M` and `N` of graded bimodules. In
degree `q` it consists of the homomorphisms of bimodules that raise the homological degree by `q`,
its differential is `f ↦ d f - (-1)^q f d`, and it is graded by the number `a` by which the
homomorphisms raise the internal degree. Its cycles are the chain maps, and its homology consists of
the morphisms of all degrees in the homotopy category.

See more: gorsky-hogancamp-hilbert-schemes-y p.19
See more: hogancamp-mellit-torus-link-homology p.6
Convention: `homComplex M N a` is the part of internal degree `a`; a complex of bimodules is recorded as the direct sum of its terms, so one linear map stands for the components of a homomorphism. -/
def homComplex (M N : BimoduleComplex k n) : GradedObject ℤ (CochainComplex (ModuleCat k) ℤ) :=
  fun a => CochainComplex.of (fun q => ModuleCat.of k (homPiece M N a q))
    (fun q => ModuleCat.ofHom
      ((supercommutator M N q).restrict fun _ hf => isBimodHom_supercommutator hf))
    fun q => by
      ext f
      exact LinearMap.congr_fun (supercommutator_supercommutator M N q f.1) _

end Published3.Soergel
