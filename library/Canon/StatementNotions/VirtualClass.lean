/-
Virtual integrals over the stable maps to the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant

/-!
# Virtual integrals over the stable maps to the resolved conifold

The zero section of the resolved conifold is a line `ℙ¹` with the normal bundle `N = O(-1) ⊕
O(-1)`.  The threefold is not compact, but a torus acts on it, and the stable maps that the torus
fixes form a compact space.  So the equivariant Gromov–Witten invariants of the threefold are
defined as integrals over this space.

Every stable map `f` of positive degree to the threefold lies in the zero section.  Its deformations
and obstructions are those of the map to `ℙ¹`, and the obstructions in `H¹(f^* N)`.  So by a theorem
of Graber and Pandharipande the invariant without marked points is the integral of the Euler class
of `R¹π_* f^* N` over the virtual class of the stable maps to `ℙ¹`, and no torus gives another
value.  For the virtual class of Behrend and Fantechi this is proved in
`GromovWitten.FixedMaps.virtualIntegral_eq_degree_cap`.

## Main definitions

* `StatementNotions.GromovWitten.virtualIntegral`: the invariants without marked points.
-/

noncomputable section

open GromovWitten

namespace StatementNotions.GromovWitten

/-- **The weights of a torus** on the tangent lines of `ℙ¹` at the two fixed points are `t` and
`-t`, those on the fibres of the one summand of `N` are `a` and `a + t`, and those on the fibres of
the other are `b` and `b + t`, for just one value of its parameters. -/
theorem torusWeight_eq_iff {u : Fin 3 → ℂ} {t a b : ℂ} :
    resolvedConifold.torusWeight u ⟨0, Nat.two_pos⟩ = ![b, t, a] ∧
      resolvedConifold.torusWeight u ⟨1, Nat.one_lt_two⟩ = ![a + t, -t, b + t] ↔
    u = ![a, b, a + b + t] := by
  have h : resolvedConifold.torusWeight u ⟨0, Nat.two_pos⟩ = ![u 1, u 2 - u 0 - u 1, u 0] ∧
      resolvedConifold.torusWeight u ⟨1, Nat.one_lt_two⟩ =
        ![u 2 - u 1, u 0 + u 1 - u 2, u 2 - u 0] := by
    constructor <;> funext i <;> fin_cases i <;>
      simp [ToricTriangulation.torusWeight, resolvedConifold, conifoldVertex,
        Matrix.det_fin_three] <;> ring
  rw [h.1, h.2]
  constructor
  · rintro ⟨h, -⟩
    have h0 : u 1 = b := congrFun h 0
    have h1 : u 2 - u 0 - u 1 = t := congrFun h 1
    have h2 : u 0 = a := congrFun h 2
    funext i
    fin_cases i
    exacts [h2, h0, by simp [← h0, ← h1, ← h2]]
  · rintro rfl
    constructor <;> funext i <;> fin_cases i <;> simp <;> ring

/-- **The tori that act on the resolved conifold**: there is one with these weights for all `t`, `a`
and `b`. -/
theorem existsUnique_torusWeight_eq (t a b : ℂ) : ∃! u : Fin 3 → ℂ,
    resolvedConifold.torusWeight u ⟨0, Nat.two_pos⟩ = ![b, t, a] ∧
      resolvedConifold.torusWeight u ⟨1, Nat.one_lt_two⟩ = ![a + t, -t, b + t] :=
  ⟨_, torusWeight_eq_iff.2 rfl, fun _ => torusWeight_eq_iff.1⟩

/-- The **virtual integral** of genus `g` and degree `d` over the stable maps to the resolved
conifold, the total space of `O(-1) ⊕ O(-1)` over `ℙ¹`: its equivariant Gromov–Witten invariant
without marked points, the integral of `1 / e(N^vir)` over the stable maps that a torus fixes, for
the virtual normal bundle `N^vir` of their space. At the two fixed points the torus acts with the
weights `t` and `-t` on the tangent line of `ℙ¹`, with `a` and `a + t` on the fibre of the one
summand, and with `b` and `b + t` on that of the other. The invariants with marked points are those
of `GromovWitten.ToricTriangulation.fixedIntegral`.

In positive degree the value is proved to be the integral of the Euler class of `R¹π_* f^* N` over
the virtual class of the space of all stable maps to `ℙ¹`, for all weights with `t ≠ 0`
(`GromovWitten.FixedMaps.virtualIntegral_eq_degree_cap`). In every degree it is proved for generic
weights to be the integral over the space of the fixed maps, with its virtual class and its virtual
normal bundle (`GromovWitten.ToricMaps.virtualIntegral_eq_integral`).

If `t = 0` the torus fixes every map to `ℙ¹` and there is no localisation.  The value there is a
default, the one for the weights `1`, `0` and `-1`.  In degree `0` no weight at a fixed point may be
`0`, else the value is a default too.

See more: fang-zong-topological-recursion-conifold p.9
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
See more: faber-pandharipande-hodge-integrals-gromov p.10
See more: faber-pandharipande-hodge-integrals-gromov p.15
See more: faber-pandharipande-hodge-integrals-gromov p.9
Convention: the value is computed by virtual localisation, for any torus action, at complex weights (p.9: t = -(P+Q)v, a = Pv, b = Qv); defaults: x/0 = 0 at d = 0, weights 1, 0, -1 at t = 0. -/
def virtualIntegral (t : ℂ) (g d : ℕ) (a b : ℂ) : ℂ :=
  let torus (t a b : ℂ) : Fin 3 → ℂ := (existsUnique_torusWeight_eq t a b : ∃! u : Fin 3 → ℂ,
    resolvedConifold.torusWeight u ⟨0, Nat.two_pos⟩ = ![b, t, a] ∧
      resolvedConifold.torusWeight u ⟨1, Nat.one_lt_two⟩ = ![a + t, -t, b + t]).choose
  resolvedConifold.fixedIntegral (if t = 0 then torus 1 0 (-1) else torus t a b) g (conifoldClass d)
    (n := 0) (fun _ => 0) fun _ _ => 1

end StatementNotions.GromovWitten
