/-
The Schrader–Shapiro embedding of the Drinfeld double of a quantum Borel subalgebra in the quantum
torus of the punctured disc.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.QuantumGroup.BorelDouble
import Canon.QuantumGroup.ClusterRealisation
import Mathlib.RingTheory.Algebraic.Integral

/-!
# The embedding of `D_q(𝔟)` in `D_n`

The sums and products along the paths of the `D_n`-quiver satisfy the relations of `D_q(𝔟)`, so
they are the values on the generators of an algebra map, which is injective for a formal `q`.

## Main definition

* `QuantumGroup.ClusterRealisation.embedding`: this map, with its injectivity.
* `QuantumGroup.ClusterRealisation.signedHom`: the same over any field, with signs for `√(-1)`.
-/

namespace QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] (v : kˣ) (I : {I : k // I * I = -1}) {n : ℕ}

/-- The images of the generators of `D_q(𝔟)`, the inverses of `K i`, `K' i` going to the inverse
monomials. -/
noncomputable def embeddingGen : BorelDouble.Gen n → DiscTorus k v n
  | .E i => imageE v I i
  | .F i => imageF v I i
  | .K i => imageK v i
  | .Kinv i => Skein.QuantumTorus.e v _ (-exponentK i)
  | .K' i => imageK' v i
  | .K'inv i => Skein.QuantumTorus.e v _ (-exponentK' i)

/-- The embedding `ι` of the Drinfeld double `D_q(𝔟)` in the quantum torus `D_n` of the punctured
disc with two marked points, `q = v ^ 2`: the algebra map with the values `imageE`, `imageF`,
`imageK` and `imageK'` on the generators `E i`, `F i`, `K i` and `K' i`, `I` being `√(-1)`, and
the proof that it is injective when `q` is formal, that is transcendental: a root of no non-zero
polynomial with integer coefficients, so that `k` is an extension of the field `ℚ(q)`.

See more: schrader-shapiro-cluster-realization-u p.13
Convention: the page's map over any field `k` with a unit `v`, `q = v ^ 2`, and a square root `I` of `-1` (the source has `ℂ(q)`); the relations hold for all these, and injectivity is claimed for the page's formal `q` alone, that is for `q` transcendental. -/
noncomputable def embedding :
    {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n //
      Transcendental ℤ ((v ^ 2 : kˣ) : k) → Function.Injective ι} :=
  ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (embeddingGen v I),
      lift_rel_of_values v I.2 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) fun _ => rfl⟩,
    fun hv => by
      have h : ∀ x : BorelDouble.Gen n,
          RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (embeddingGen v I),
          lift_rel_of_values v I.2 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun _ => rfl) fun _ => rfl⟩ (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) =
          embeddingGen v I x :=
        fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)
      exact injective_of_values_of_ne v I.2 (fun h4 => hv.pow (by norm_num : 0 < 4)
        (h4 ▸ isAlgebraic_one)) _
        fun i => ⟨h (.E i), h (.F i), h (.K i), h (.K' i)⟩⟩

/-- The values on the generators with the signs `1` and `-1` in the place of the two `√(-1)`,
which every field has. -/
noncomputable def signedGen : BorelDouble.Gen n → DiscTorus k v n
  | .E i => pathImage v false i
  | .F i => -pathImage v true i.rev
  | .K i => imageK v i
  | .Kinv i => Skein.QuantumTorus.e v _ (-exponentK i)
  | .K' i => imageK' v i
  | .K'inv i => Skein.QuantumTorus.e v _ (-exponentK' i)

/-- The map `signedGen` extended to `D_q(𝔟)`; it differs from `embedding` by the automorphism
`E i ↦ c E i`, `F i ↦ c⁻¹ F i` of `D_q(𝔟)` with `c * √(-1) = 1`. -/
noncomputable def signedHom : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (signedGen v),
    lift_rel_of_values v (one_mul (-1 : k)) _ (fun _ => (one_smul k _).symm)
      (fun _ => (neg_one_smul k _).symm) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩

end QuantumGroup.ClusterRealisation
