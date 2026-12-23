import Canon.AlgebraicGeometry.IndCoh.Monoidal.Rigid
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Finsupp.Span

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Monoidal.Rigid

open TensorProduct

/-- The cocharacter lattice `X_*(G_m) = ℤ` with its dominance order, which is discrete (`G_m` has
no coroots). -/
def GmCoweight : Type := ℤ

instance : AddCommGroup GmCoweight := inferInstanceAs (AddCommGroup ℤ)

/-- The dominance order on `X_*(G_m)`: `λ ≤ μ` iff `μ - λ` is a sum of positive coroots, i.e.
`λ = μ`. -/
instance : Preorder GmCoweight where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans

/-- `B_λ(k) = k · T^λ` in `k[ℤ]`. -/
noncomputable def gmPiece (k : Type) [CommRing k] (i : GmCoweight) :
    Submodule k (AddMonoidAlgebra k ℤ) :=
  LinearMap.range (AddMonoidAlgebra.lsingle (R := k) (S := k) (show ℤ from i))

/-- `k ≃ B_λ(k)`, `c ↦ c T^λ`. -/
noncomputable def gmPieceEquiv (k : Type) [CommRing k] (i : GmCoweight) : k ≃ₗ[k] gmPiece k i :=
  LinearEquiv.ofInjective (AddMonoidAlgebra.lsingle (R := k) (S := k) (show ℤ from i))
    fun _ _ h => Finsupp.single_injective (show ℤ from i)
      (congrArg AddMonoidAlgebra.coeff h :)

/-- The datum of `G_m` over a commutative ring `k`: `B(k) = k[ℤ]`, `B_λ(k) = k · T^λ`. -/
noncomputable def gmDatum (k : Type) [CommRing k] :
    _root_.AlgebraicGeometry.TannakianMonoidDatum k GmCoweight where
  B := CommBialgCat.of k (AddMonoidAlgebra k ℤ)
  piece := gmPiece k
  finite_piece i := Module.Finite.equiv (gmPieceEquiv k i)
  free_piece i := Module.Free.of_equiv (gmPieceEquiv k i)
  monotone_piece i j (h : i = j) := h ▸ le_rfl
  iSup_piece := by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | single a c => exact Submodule.mem_iSup_of_mem (show GmCoweight from a) ⟨c, rfl⟩
  comul_mem i {b} hb := by
    obtain ⟨c, rfl⟩ := hb
    refine ⟨⟨AddMonoidAlgebra.single (show ℤ from i) 1, 1, rfl⟩ ⊗ₜ
      ⟨AddMonoidAlgebra.single (show ℤ from i) c, c, rfl⟩, ?_⟩
    rw [TensorProduct.map_tmul]
    exact (AddMonoidAlgebra.comul_single (R := k) (show ℤ from i) c).symm
  one_mem := ⟨1, rfl⟩
  mul_le i j := by
    rw [Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, (AddMonoidAlgebra.single_mul_single (R := k) ..).symm⟩

/-- `B(ℤ) = ℤ[X_*(G_m)]`, the datum of the torus `G_m` over `k = ℤ` (MV §11 for `G = G_m`, whose
dual group `G̃_ℤ = Spec ℤ[T, T⁻¹]` is `G_m` over `ℤ`).
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, §11, equations (11.7)–(11.9), for the torus `G = G_m`.
Catalogue: rt-con-algebra-structure-b-affine-monoid-g-k-spec. -/
noncomputable def gmDatumInt : _root_.AlgebraicGeometry.TannakianMonoidDatum ℤ GmCoweight :=
  gmDatum ℤ

end RT.Witnesses.AlgebraicGeometry.IndCoh.Monoidal.Rigid
