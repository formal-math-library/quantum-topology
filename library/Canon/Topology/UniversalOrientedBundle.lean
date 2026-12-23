import Canon.Topology.InfiniteGrassmannian
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Orientation

/-!
# The universal oriented `n`-plane bundle

`TopCat.universalOrientedBundle n` is the universal oriented `n`-plane bundle
`Ẽ_n(ℝ^∞) → G̃_n(ℝ^∞)`: its projection together with the structure of an oriented real vector
space on each fibre. Its base `TopCat.infiniteOrientedGrassmannian n` is the space of the
oriented linear subspaces of dimension `n` of `ℝ^∞`, the union of the oriented Grassmannians
`G̃_n(ℝ^q)` with the topology of the union; its total space is the subspace of the product of
the base with `ℝ^∞` on the pairs of an oriented plane and a vector of that plane, and the fibre
over an oriented plane is that plane, with its orientation.

`TopCat.orientedGrassmannianCover n` is the continuous map `G̃_n(ℝ^∞) → G_n(ℝ^∞)` that forgets
the orientation, the double cover `BSO(n) → BO(n)`.
-/

namespace TopCat

/-- The space `ℝ^∞` of the finitely supported sequences of real numbers, the union of the
spaces `ℝ^q`, each embedded by `TopCat.finiteCoordinates`, with the topology of the union: a
set of sequences is open exactly when, for every `q`, the vectors of `ℝ^q` that lie in it form
an open set. -/
noncomputable def realInfinity : TopCat :=
  @TopCat.of (ℕ →₀ ℝ)
    (⨆ q : ℕ, TopologicalSpace.coinduced (finiteCoordinates q) inferInstance)

/-- The oriented plane of `ℝ^∞` spanned by an orthonormal frame of `n` vectors of `ℝ^q`, a
point of the Stiefel manifold `V_n(ℝ^q)`: the span of the frame, a linear subspace of dimension
`n` of `ℝ^q ⊂ ℝ^∞`, with the orientation of which the frame is a positive basis. -/
noncomputable def infiniteOrientedGrassmannianSpan {n q : ℕ}
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    Σ W : {W : Submodule ℝ (ℕ →₀ ℝ) // Module.rank ℝ W = n},
      {o : Orientation ℝ W.1 (Fin n) //
        ∃ b : Module.Basis (Fin n) ℝ W.1, b.orientation (M := W.1) = o} :=
  ⟨infiniteGrassmannianSpan v,
    ⟨(Module.Basis.span (v.2.linearIndependent.map' (finiteCoordinates q)
      (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q)))).orientation
        (M := (infiniteGrassmannianSpan v).1), _, rfl⟩⟩

/-- The oriented Grassmannian `G̃_n(ℝ^∞)` of the oriented `n`-planes of `ℝ^∞`, a topological
space. Its points are the pairs of a linear subspace of dimension `n` of `ℝ^∞` and an
orientation of that subspace, a class of its ordered bases under the changes of basis of
positive determinant. It is the union over `q` of the oriented Grassmannians `G̃_n(ℝ^q)`, the
images of the maps `TopCat.infiniteOrientedGrassmannianSpan` from the Stiefel manifolds
`V_n(ℝ^q)` of orthonormal `n`-frames of `ℝ^q`; each `G̃_n(ℝ^q)` has the quotient topology of
`V_n(ℝ^q)`, in which two frames are identified exactly when they span the same subspace with
the same orientation, and the union has the direct limit topology: a set `U` of oriented planes
is open exactly when, for every `q`, the frames of `V_n(ℝ^q)` whose oriented plane lies in `U`
form an open set of frames. -/
noncomputable def infiniteOrientedGrassmannian (n : ℕ) : TopCat :=
  @TopCat.of (Σ W : {W : Submodule ℝ (ℕ →₀ ℝ) // Module.rank ℝ W = n},
      {o : Orientation ℝ W.1 (Fin n) //
        ∃ b : Module.Basis (Fin n) ℝ W.1, b.orientation (M := W.1) = o})
    (⨆ q : ℕ, TopologicalSpace.coinduced (infiniteOrientedGrassmannianSpan (n := n) (q := q))
      instTopologicalSpaceSubtype)

/-- The bijection of the fibre of the projection `(ℓ, v) ↦ ℓ` over an oriented plane `ℓ` with
the subspace beneath `ℓ`: it sends the point `(ℓ, v)` to the vector `v`, and its inverse sends
`v` to `(ℓ, v)`. -/
def universalOrientedBundle.fibreEquiv {n : ℕ} (ℓ : infiniteOrientedGrassmannian n) :
    {z : {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1} // z.1.1 = ℓ} ≃
      ℓ.1.1 where
  toFun z := ⟨z.1.1.2, (congrArg (fun X : infiniteOrientedGrassmannian n =>
    (z.1.1.2 : ℕ →₀ ℝ) ∈ X.1.1) z.2).mp z.1.2⟩
  invFun v := ⟨⟨(ℓ, v.1), v.2⟩, rfl⟩
  left_inv := by
    rintro ⟨z, rfl⟩
    rfl
  right_inv _ := rfl

/-- The universal oriented `n`-plane bundle `Ẽ_n(ℝ^∞) → G̃_n(ℝ^∞)`: the pair of its projection,
a continuous map, and of the structure of an oriented real vector space on each fibre of the
projection. The base is the oriented Grassmannian
`G̃_n(ℝ^∞) = TopCat.infiniteOrientedGrassmannian n`, the union of the spaces `G̃_n(ℝ^q)` of the
oriented `n`-planes of `ℝ^q`, each with the quotient topology of the Stiefel manifold of
`n`-frames of `ℝ^q`, with the topology of the union. The total space `Ẽ_n(ℝ^∞)` is the subspace
of the product `G̃_n(ℝ^∞) × ℝ^∞` on the pairs `(ℓ, v)` of an oriented plane `ℓ` and a vector `v`
of the subspace beneath `ℓ`, and the projection is `(ℓ, v) ↦ ℓ`. The fibre over `ℓ = (W, o)` is
made a real vector space by the bijection `(ℓ, v) ↦ v` with `W`, so that
`t₁ (ℓ, v₁) + t₂ (ℓ, v₂) = (ℓ, t₁ v₁ + t₂ v₂)`, and its orientation is the one that this
bijection carries to the orientation `o` of `W`.

See more: standard textbooks
Convention: the bundle is the pair of its continuous projection and of the structure of an oriented real vector space on each fibre (an additive group, a real module, an orientation). `ℝ^∞` has the topology of the union of the `ℝ^q`; frames are orthonormal; for `n = 0` the base is a point. -/
noncomputable def universalOrientedBundle (n : ℕ) :
    (π : TopCat.of {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1} ⟶
      infiniteOrientedGrassmannian n) ×'
      ∀ ℓ : infiniteOrientedGrassmannian n,
        (_ : AddCommGroup {z // π.hom z = ℓ}) ×' (_ : Module ℝ {z // π.hom z = ℓ}) ×'
          Orientation ℝ {z // π.hom z = ℓ} (Fin n) :=
  ⟨TopCat.ofHom (Y := infiniteOrientedGrassmannian n) ⟨fun z => z.1.1,
    (continuous_fst (X := infiniteOrientedGrassmannian n) (Y := realInfinity)).comp
      continuous_subtype_val⟩, fun ℓ =>
    letI := (universalOrientedBundle.fibreEquiv ℓ).addCommGroup
    letI := (universalOrientedBundle.fibreEquiv ℓ).module ℝ
    ⟨inferInstance, inferInstance,
      Orientation.map (Fin n) ((universalOrientedBundle.fibreEquiv ℓ).linearEquiv ℝ).symm
        (ℓ.2 : Orientation ℝ ℓ.1.1 (Fin n))⟩⟩

/-- The forgetful double cover `π_n : BSO(n) → BO(n)`, as a continuous map. Its source is the
oriented Grassmannian `G̃_n(ℝ^∞) = TopCat.infiniteOrientedGrassmannian n` of the oriented
`n`-planes of `ℝ^∞`, which stands for `BSO(n)`; its target is the Grassmannian
`G_n(ℝ^∞) = TopCat.infiniteGrassmannian n` of the `n`-planes of `ℝ^∞`, which stands for `BO(n)`;
and it sends an oriented plane, a subspace of dimension `n` with an orientation, to its
underlying subspace. For `n ≥ 1` it is a covering map with two sheets: the two points over a
plane are the plane with its two orientations.

See more: standard textbooks
Convention: `n = 0` is allowed: both spaces are then points and the map is a bijection, not a double cover. The Grassmannians are the spaces of the (oriented) linear subspaces of dimension `n` of the space `ℝ^∞` of finitely supported sequences, with the topology of the union of those of the `ℝ^q`. -/
noncomputable def orientedGrassmannianCover (n : ℕ) :
    infiniteOrientedGrassmannian n ⟶ infiniteGrassmannian n :=
  TopCat.ofHom (X := infiniteOrientedGrassmannian n) (Y := infiniteGrassmannian n)
    ⟨fun X => X.1, continuous_iSup_dom.2 fun q =>
      continuous_coinduced_dom.2 (continuous_iSup_rng (i := q) continuous_coinduced_rng)⟩

end TopCat
