/-
The value of a node whose level is joined to rings and strands with a known number.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Connected
import Canon.Trisection.Dichromatic.Proofs.LevelSeam
import Canon.Trisection.Proofs.ChainMail.Sum.Join

/-!
# Nodes with a level joined to rings and strands

Let the level of a node, joined to a sphere along `n₄` pairs of discs, be surgery on `n₃` unlinked
rings beside strands whose number is `D ^ n₃ * c ^ (n₁ - n₀) * Z`, where `D` is the dimension of
the category and `c` the factor of a circle.  Each further pair of discs multiplies the value by
`D` and adds a 1-handle, so the value of the node is `Z * c ^ (1 - χ)`.

## Main results

* `HandleCalculus.Inclusion.eq_of_levelJoin`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold sphericalDim gaussSum gaussSumInv)

namespace HandleCalculus.Inclusion

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [BraidedCategory D] [Canon.RibbonCategory D] [Canon.IsFusionCategory k D]
  [Canon.HasScalarEnd_o k (𝟙_ D)] [Fintype (SimpleClass D)]
  [∀ s : SimpleClass D, Canon.HasScalarEnd_o k s.rep]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {N : Cerf.Node X} {o : Manifold.Orientation (𝓡 4) X}

/-- **The value of a node from a join of its level.**  The value of a node, read in a level copy
whose join with a sphere is surgery on rings with the number `D ^ n₃ * c ^ (n₁ - n₀) * Z` of the
strands beside them, is `Z * c ^ (1 - χ)`. -/
theorem eq_of_levelJoin (hp : gaussSum k D ≠ 0) (hq : gaussSumInv k D ≠ 0)
    {u : SimpleClass D → k} {c Z z : k} (hc : c ≠ 0) (hd : sphericalDim k D ≠ 0)
    (hN : N.IsRegular) (hz : HasNodeValue u c (sphericalDim k D) N o z)
    {ι : Type} [Finite ι] [Nonempty ι] (hm : 0 < N.count) {n₀ n₁ n₃ : ℕ}
    {Y P : ClosedOrientedManifold 3} {j : Y.carrier → X}
    {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {T' : Fin N.count → ℝ → TangentBundle (𝓡 3) P.carrier} {F K : SpatialFramedLink}
    {e : Fin N.count ≃ Fin K.numComponents} (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hP : IsPairPresentation P T' F K e) (hjoin : ChainMail.IsSphereJoin ι Y T P T')
    (hlk : F.linkingMatrix = 0) (hF : F.numComponents = n₃)
    (hsum : pairSum k F K (fun _ => u) = sphericalDim k D ^ n₃ * c ^ ((n₁ : ℤ) - n₀) * Z) :
    z = Z * c ^ (1 - ((n₀ : ℤ) - n₁ + N.count - n₃ + Nat.card ι)) := by
  obtain ⟨Y₀, j₀, T₀, F₀, K₀, e₀, hj₀, hT₀, hP₀, rfl⟩ := hz
  obtain ⟨ψ, hψ, hpres⟩ := hj₀.exists_diffeomorph hN hj
  have hP₁ : IsPairPresentation Y T F₀ K₀ e₀ := hP₀.map ψ hpres fun i t => by
    refine hj.tangentMap_injective ?_
    rw [← tangentMap_comp_at _ (hj.1.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp)), show j ∘ ψ = j₀ from funext hψ, hT₀, hT]
  have : ConnectedSpace P.carrier := by
    obtain ⟨-, τ, χ, σ, -, g, -⟩ := id hP
    exact g.connectedSpace
  obtain ⟨J, hJ, hcount, hJval⟩ :=
    IsPairPresentation.exists_of_isSphereJoin (k := k) (C := D) hm hjoin hP₁
  have hval : pairSum k F K (fun _ => u) =
      sphericalDim k D ^ (Nat.card ι - 1) * pairValue k F₀ K₀ fun _ => u :=
    (pairValue_eq_pairSum hlk K _).symm.trans ((HasPairValue.eq hp hq (W := fun _ => u)
      ⟨F, K, e, hP, rfl⟩ ⟨J, K₀, e₀, hJ, rfl⟩).trans (hJval _))
  have hn : oneHandleCount F₀ + Nat.card ι = n₃ + 1 := by
    have h := (oneHandleCount_eq_of_isPairPresentation hP hJ).trans hcount
    have := Nat.card_pos (α := ι)
    rw [oneHandleCount, sigmaPos_add_sigmaNeg_eq_zero hlk, Nat.sub_zero, hF] at h
    omega
  have := Nat.card_pos (α := ι)
  rw [div_eq_iff (mul_ne_zero (zpow_ne_zero _ hc) (pow_ne_zero _ hd))]
  refine mul_left_cancel₀ (pow_ne_zero (Nat.card ι - 1) hd) ?_
  rw [← hval, hsum, show n₃ = Nat.card ι - 1 + oneHandleCount F₀ by omega, pow_add,
    show 1 - ((n₀ : ℤ) - n₁ + N.count - (Nat.card ι - 1 + oneHandleCount F₀ : ℕ) + Nat.card ι) =
      (n₁ : ℤ) - n₀ + -((N.count : ℤ) - oneHandleCount F₀) by omega,
    zpow_add₀ hc, zpow_neg]
  field_simp

end HandleCalculus.Inclusion

end
