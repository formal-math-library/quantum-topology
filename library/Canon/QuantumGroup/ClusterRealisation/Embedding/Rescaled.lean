/-
The Schrader–Shapiro embedding of the Drinfeld double in the quantum torus of the punctured disc,
with rescaled generators.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.RescaledInjective
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.QuantumGroup.BorelDouble
import Canon.QuantumGroup.ClusterRealisation

/-!
# Rescaled Schrader–Shapiro embeddings

The relations of `D_q(𝔟)` see only the product `-1` of the two factors in front of the path sums
of p.13, so for every unit `c` the factors may be `c` and `-c⁻¹`; `c = √(-1)` gives the factors of
the page, and `c = 1` needs no square root of `-1`.

## Main definitions

* `FurtherTheory.ClusterRealisation.rescaledEmbedding`: this map, with its injectivity.
* `QuantumGroup.ClusterRealisation.IsRescaledEmbedding`: to be an injective map with these values.
-/

namespace QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] (v c : kˣ) {n : ℕ}

/-- An algebra map `ι` from `D_q(𝔟)` to the quantum torus `D_n` of the punctured disc, `q = v ^ 2`,
is the Schrader–Shapiro embedding with generators rescaled by the unit `c`: it is injective, it
sends `E i` to `c` times the sum along the `V`-path of `i`, `F (θ i)` to `-c⁻¹` times that along
the `Λ`-path of `i`, and `K i`, `K' i` to `imageK`, `imageK'`.

See more: schrader-shapiro-cluster-realization-u p.13
Convention: the page's embedding is `c = √(-1)`, where `-c⁻¹ = c`; the others are it composed with the automorphism `E i ↦ a E i`, `F i ↦ a⁻¹ F i`, and `c = 1` needs no `√(-1)` in `k`; any field and unit `v`, injectivity being part of the predicate. -/
def IsRescaledEmbedding (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n) : Prop :=
  Function.Injective ι ∧
    ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = (c : k) • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i.rev) = (-((c⁻¹ : kˣ) : k)) • pathImage v true i ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i

end QuantumGroup.ClusterRealisation

namespace FurtherTheory.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] (v c : kˣ) {n : ℕ}

/-- The images of the generators of `D_q(𝔟)` for the factors `c` and `-c⁻¹`, the inverses of
`K i`, `K' i` going to the inverse monomials. -/
noncomputable def rescaledGen : BorelDouble.Gen n → DiscTorus k v n
  | .E i => (c : k) • pathImage v false i
  | .F i => (-((c⁻¹ : kˣ) : k)) • pathImage v true i.rev
  | .K i => imageK v i
  | .Kinv i => Skein.QuantumTorus.e v _ (-exponentK i)
  | .K' i => imageK' v i
  | .K'inv i => Skein.QuantumTorus.e v _ (-exponentK' i)

/-- These values satisfy the relations of `D_q(𝔟)`. -/
theorem lift_rescaledGen_rel ⦃x y : FreeAlgebra k (BorelDouble.Gen n)⦄
    (h : BorelDouble.Rel k (v ^ 2) n x y) :
    FreeAlgebra.lift k (rescaledGen v c) x = FreeAlgebra.lift k (rescaledGen v c) y :=
  lift_rel_of_values v (a₀ := (c : k)) (b₀ := -((c⁻¹ : kˣ) : k)) (by simp) _ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h

/-- The algebra map with these values is injective where `q ^ 4 ≠ 1`. -/
theorem lift_rescaledGen_injective (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1) :
    Function.Injective (RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (rescaledGen (n := n) v c), lift_rescaledGen_rel v c⟩) := by
  have h := fun x : BorelDouble.Gen n => (RingQuot.liftAlgHom_mkAlgHom_apply k _
    (lift_rescaledGen_rel v c) _).trans (FreeAlgebra.lift_ι_apply (rescaledGen v c) x)
  exact injective_of_scaled_values v c.ne_zero (neg_ne_zero.2 (Units.ne_zero _)) hv _
    fun i => ⟨h (.E i), h (.F i), h (.K i), h (.K' i)⟩

/-- The Schrader–Shapiro embedding of `D_q(𝔟)` in the quantum torus `D_n` of the punctured disc,
`q = v ^ 2`, with `E i` and `F i` rescaled by the unit `c`: the algebra map that sends `E i` to
`c` times the sum along the `V`-path of `i`, `F (θ i)` to `-c⁻¹` times that along the `Λ`-path of
`i`, and `K i`, `K' i` to the monomials `imageK`, `imageK'`, and the proof that it is injective
where `q ^ 4 ≠ 1`.

See more: schrader-shapiro-cluster-realization-u p.13
Convention: the page's map is `c = √(-1)` (then `-c⁻¹ = c`); any field, unit `v` and unit `c` are allowed (source: `ℂ(q)`), so `c = 1` needs no `√(-1)`; the others are it after the automorphism `E i ↦ a E i`, `F i ↦ a⁻¹ F i`; injectivity is claimed for `q ^ 4 ≠ 1`, so for the page's formal `q`. -/
noncomputable def rescaledEmbedding :
    {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n //
      ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1 → Function.Injective ι} :=
  ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (rescaledGen v c), lift_rescaledGen_rel v c⟩,
    lift_rescaledGen_injective v c⟩

end FurtherTheory.ClusterRealisation
