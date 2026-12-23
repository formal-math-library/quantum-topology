/-
Jones, Planar algebras I, Example 2.4: the planar algebra BMW and the algebras of Birman,
Murakami and Wenzl: proof.
-/
import Canon.PlanarAlgebra.BMW.Statements
import Canon.Lemmas.BMWPlanar.Main
import Canon.Lemmas.BMWPlanar.Levels

/-!
# The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras: proof

The proof of Example 2.4 of Jones's Planar algebras I is
`PlanarAlgebraB.BMW.presented_insert_loop_bijective_bmwAlgebra`, which assembles four parts
(`PlanarAlgebraB.BMW.presented_bijective_bmwAlgebra_of_parts`):

* surjective algebra maps from the Birman–Murakami–Wenzl algebras to the algebras of the planar
  algebra (`PlanarAlgebraB.BMW.exists_algHom_surjective`);
* algebra maps back, found over the ring of Laurent polynomials in the two parameters and
  brought to all complex parameters (`PlanarAlgebraB.BMW.exists_algHom_presented_of_generic`);
* Kauffman's invariant of regular isotopy (`Skein.KauffmanSphere.isKauffmanLambda_value`);
* the linear forms on closed networks and on tangles with one string that it gives
  (`PlanarAlgebraB.BMW.exists_closedForms`), which compute the partition function.

The comparison of the algebras with those that the relations (i) to (v) alone give is
`PlanarAlgebraB.BMW.mk_insert_loop_eq_zero_iff` and
`PlanarAlgebraB.BMW.mk_insert_loop_zero_eq_zero_iff`.
-/

namespace PlanarAlgebraB

namespace BMW

/-- **The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras** (Jones, Planar
algebras I, Example 2.4).  For non-zero complex numbers `a` and `x`, the algebras of the planar
algebra with labels `R`, `Q`, the relations (i) to (v) of BMW and the value `(a + a⁻¹) / x - 1`
of a closed string are the Birman–Murakami–Wenzl algebras, by the one homomorphism that takes the
placed boxes to the generators and their inverses; they have dimension at most
`1 · 3 · 5 ⋯ (2 n - 1)`; they are the algebras that the relations (i) to (v) alone give in an
increasing union; the quotient maps present a planar algebra when `a + a⁻¹ ≠ x`, with
one-dimensional spaces of closed networks; and every non-empty closed network has a link
diagram, its partition function being the value of a closed string times Kauffman's invariant
of regular isotopy of any of its link diagrams.

Route: the argument of the source on its page 32, in its three steps. (1) The homomorphism between
the algebras of the planar algebra and those of [BiW], [Mu], which the source defines on R and Q and
calls surjective: here the surjections go from the Birman–Murakami–Wenzl algebra W n to the algebra
P n of the planar algebra, `PlanarAlgebraB.BMW.exists_algHom_surjective` (the defining relations of
W n hold for the placed boxes, and these generate P n), and the homomorphism of the source from P n
to W n is `PlanarAlgebraB.BMW.exists_algHom_presented_of_generic`. (2) The dimension count of [BiW],
that W n has dimension 1 · 3 · 5 ⋯ (2 n - 1), is `BMWAlgebraB.finrank_eq`, with
`BMWAlgebraB.finite`; the bound, the isomorphism, planarity and the one-dimensional spaces of closed
networks follow in `PlanarAlgebraB.BMW.presented_bijective_bmwAlgebra_of_parts`, and the three steps
are put together in `PlanarAlgebraB.BMW.presented_insert_loop_bijective_bmwAlgebra`. (3) The
polynomial of [Ka2], Kauffman's invariant of regular isotopy with parameters a and x, is
`Skein.KauffmanSphere.isKauffmanLambda_value`. Departures: the source does not say why its
homomorphism respects the relations nor why the closed networks do not all vanish; here the map from
P n to W n comes from the injectivity of the surjection over the ring of Laurent polynomials in the
two parameters (`PlanarAlgebraB.BMW.injective_of_generic`, by the trace criterion
`BMWAlgebraB.eq_zero_of_trace_mul_eq_zero_of_isDomain`) and a change of scalars to the complex
parameters, which uses a linear form on the closed networks that is one on the empty network; this
form, and the form on the tangles with one string, are `PlanarAlgebraB.BMW.exists_closedForms`
applied to Kauffman's invariant of the link diagram of a network, which is unchanged by the isotopy
moves (`PlanarAlgebraB.BMW.value_step`), satisfies the relations (i) to (v)
(`PlanarAlgebraB.BMW.value_diagramOfWord_relation`) and is multiplied by the value of a closed
string by a closed string beside or around a network (`PlanarAlgebraB.BMW.value_loop`,
`PlanarAlgebraB.BMW.value_circle`, `PlanarAlgebraB.BMW.value_around`); the same two forms compute
the partition function. Beyond the source's lines: that the algebras are those of the increasing
union for (i) to (v) alone is `PlanarAlgebraB.BMW.mk_insert_loop_eq_zero_iff` (on at least one
string the value of a closed string follows from (i) to (v),
`PlanarAlgebraB.BMW.relationSpan_relationsWithLoop`) and
`PlanarAlgebraB.BMW.mk_insert_loop_zero_eq_zero_iff` (by the injectivity of the map that adds a
string to a closed network); that every closed network has a link diagram is
`PlanarAlgebraB.BMW.nonempty_linkDiagrams`. -/
theorem presented_bijective_bmwAlgebra_proved (a x : ℂˣ) :
    let S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)) :=
      insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)
    (∀ n : ℕ,
      (∃! φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB ℂ a x n)ˣ) ∧
          φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB ℂ a x n)ˣ)) ∧
      (∀ φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n, (∀ i : Fin (n - 1),
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB ℂ a x n)ˣ) ∧
          φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB ℂ a x n)ˣ)) → Function.Bijective φ) ∧
      Module.Finite ℂ (Presented ℂ S n) ∧
      Module.finrank ℂ (Presented ℂ S n) ≤ Nat.doubleFactorial (2 * n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : MonoidAlgebra ℂ (TangleB Label false n n),
      Presented.mk ℂ S n y = 0 ↔ Presented.mk ℂ (relations a (x : ℂ)) n y = 0) ∧
    (∀ y : MonoidAlgebra ℂ (TangleB Label false 0 0),
      Presented.mk ℂ S 0 y = 0 ↔
        Presented.incl ℂ (relations a (x : ℂ)) 0 (Presented.mk ℂ (relations a (x : ℂ)) 0 y) = 0) ∧
    ∃ Φ : Presentation ℂ Label (fun k => Presented ℂ S k) (Presented.incl ℂ S),
      (∀ k : ℕ, Φ.toFun k = Presented.mk ℂ S k) ∧
      ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ x → Φ.IsPlanar) ∧
      Module.finrank ℂ (Presented ℂ S 0) = 1 ∧
      Module.finrank ℂ (Φ.straight 1 1) = 1 ∧
      ∃ Λ : Diagram.PD → ℂ, LinkPoly.IsKauffmanLambda a (x : ℂ) Λ ∧
        ∀ (s : Bool) (T : TangleB Label s 0 0), T ≠ 1 →
          (linkDiagrams T).Nonempty ∧ ∀ D ∈ linkDiagrams T,
            Φ.partitionFunction s (MonoidAlgebra.of ℂ _ T) =
              (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1) * Λ D := by
  intro S
  obtain ⟨h1, Φ, h2, h3, h4, h5, Λ, hΛ, h6⟩ :=
    presented_insert_loop_bijective_bmwAlgebra a x S rfl
  exact ⟨h1, fun n hn y => mk_insert_loop_eq_zero_iff a x S rfl hn y,
    fun y => mk_insert_loop_zero_eq_zero_iff a x S rfl y,
    Φ, h2, h3, h4, h5, Λ, hΛ, fun s T hT => ⟨nonempty_linkDiagrams T, h6 s T hT⟩⟩

end BMW

end PlanarAlgebraB
