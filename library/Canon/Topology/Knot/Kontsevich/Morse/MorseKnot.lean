import Canon.Topology.Knot.Isotopy

noncomputable section

open Set Real

namespace ParametrizedKnot

variable (f : ParametrizedKnot)

/-- The height `t(θ) = x₂(f(e^{iθ}))` along the knot.
Choice: the page prints only `ℝ³ = ℂ_z × ℝ_t`; we read `(x₀, x₁, x₂) ↦ (x₀ + i x₁, x₂)`,
in the printed order of factors, so `t = x₂`; `height` is `t ∘ f ∘ exp`, `2π`-periodic in
`θ` (`height_periodic`) and smooth (`contDiff_height_due`), so
the value `0` that `deriv` takes where a function is not
differentiable never enters `IsMorse`.
See more: chmutov-duzhin-kontsevich-integral, §3.1, unnumbered (prose).
Catalogue: qt-def-morse-knot. -/
def height (θ : ℝ) : ℝ := f (Circle.exp θ) 2

/-- The horizontal coordinate `z(θ) = x₀ + i x₁` along the knot.
Choice: the page does not print `z` in real coordinates; we take
`z = x₀ + i x₁`, so `(Re z, Im z, t)` is the standard orientation of `ℝ³`; the
conjugate choice would give the mirror knot, so the Kontsevich integrand and mirror-image
statements must use this handedness. Under it every crossing of the library's trefoil
projection is negative (`horizontal_trefoil_crossing_sign`, `horizontal_trefoil_eq_imp`).
See more: chmutov-duzhin-kontsevich-integral, §3.1, unnumbered (prose).
Catalogue: qt-def-morse-knot. -/
def horizontal (θ : ℝ) : ℂ := ⟨f (Circle.exp θ) 0, f (Circle.exp θ) 1⟩

/-- A Morse knot: the height has only nondegenerate critical points.
The condition is stated in the knot's own parameter `θ`; the choice `t = x₂` is inherited from
`height`.
See more: chmutov-duzhin-kontsevich-integral, §3.1, unnumbered (prose).
Catalogue: qt-def-morse-knot. -/
def IsMorse : Prop := ∀ θ, deriv f.height θ = 0 → deriv (deriv f.height) θ ≠ 0

end ParametrizedKnot
