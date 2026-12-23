import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Widening.Agreement

noncomputable section

universe u

namespace TetrahedralGluing

open QuantumGroup TuraevViro Finset

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- For `r ≥ 3`, `q` with `q²` a primitive `r`-th root of unity (`IsTuraevViroRoot r q`), an
edge colouring `c` of the gluing that is admissible at level `r`, and a tetrahedron `t`, let
`i, j, k, l, m, n` be the colours of the edges `01, 02, 12, 23, 13, 03` of `t` and let
`T₁, …, T₄`, `Q₁, Q₂, Q₃` be the face and quadrilateral half-sums `(i+j+k)/2`, `(i+m+n)/2`,
`(j+l+n)/2`, `(k+l+m)/2`, `(i+j+l+m)/2`, `(i+k+l+n)/2`, `(j+k+m+n)/2`, given by their doubles.
Then the weight of `t` is the tetrahedral coefficient written out: the product of the factorials
`[Q_b − T_a]!` over the six colour factorials, times the alternating Racah sum
`∑_{z = max T}^{min Q} (−1)^z [z+1]! / (∏_a [z − T_a]! ∏_b [Q_b − z]!)`, with `[x]!` the product
of `(q^s − q^{−s}) / (q − q^{−1})` for `s = 1, …, x`; differences are taken in the integers.
See more: detcherry-kalfagianni-yang-tv-volume, §2.2, unnumbered (following Definition 2.6).
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedronWeight_eq_printed (r : ℕ) (q : ℂˣ) (hr : 3 ≤ r) (hq : IsTuraevViroRoot r q)
    (c : g.Edge → ℕ) (hc : g.IsAdmissibleColoring r c) (t : τ) (i j k l m n : ℕ)
    (hi : g.tetrahedronColoring c t (tetrahedronEdge 0 1) = i)
    (hj : g.tetrahedronColoring c t (tetrahedronEdge 0 2) = j)
    (hk : g.tetrahedronColoring c t (tetrahedronEdge 1 2) = k)
    (hl : g.tetrahedronColoring c t (tetrahedronEdge 2 3) = l)
    (hm : g.tetrahedronColoring c t (tetrahedronEdge 1 3) = m)
    (hn : g.tetrahedronColoring c t (tetrahedronEdge 0 3) = n)
    (T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℕ) (e₁ : 2 * T₁ = i + j + k) (e₂ : 2 * T₂ = i + m + n)
    (e₃ : 2 * T₃ = j + l + n) (e₄ : 2 * T₄ = k + l + m) (f₁ : 2 * Q₁ = i + j + l + m)
    (f₂ : 2 * Q₂ = i + k + l + n) (f₃ : 2 * Q₃ = j + k + m + n) :
    let P : ℕ → ℂ := fun x => ∏ s ∈ range x,
      ((q : ℂ) ^ ((s : ℤ) + 1) - (q : ℂ) ^ (-((s : ℤ) + 1))) / ((q : ℂ) - (q : ℂ)⁻¹)
    let F : ℤ → ℂ := fun d => P d.toNat
    let T : Fin 4 → ℕ := ![T₁, T₂, T₃, T₄]
    let Q : Fin 3 → ℕ := ![Q₁, Q₂, Q₃]
    g.tetrahedronWeight q c t =
      (∏ a, ∏ b, F ((Q b : ℤ) - T a)) / (P i * P j * P k * P l * P m * P n) *
        ∑ z ∈ Icc (max (max T₁ T₂) (max T₃ T₄)) (min Q₁ (min Q₂ Q₃)),
          (-1) ^ z * P (z + 1) / ((∏ a, F ((z : ℤ) - T a)) * ∏ b, F ((Q b : ℤ) - z)) := by
  subst hi hj hk hl hm hn
  have swap : ∀ x y z : ℕ, IsAdmissibleColorTriple r x y z → IsAdmissibleColorTriple r x z y := by
    intro x y z h
    obtain ⟨hx, hy, hz, h₁, h₂, h₃, he, hs⟩ := h
    have hsum : x + z + y = x + y + z := by omega
    exact ⟨hx, hz, hy, by omega, by omega, by omega, hsum ▸ he, by omega⟩
  have h₁ := swap _ _ _ (hc t 3)
  have h₂ := hc t 1
  have h₃ := hc t 2
  have h₄ := hc t 0
  have hq' : IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
    rw [← Units.val_pow_eq_pow_val]
    exact IsPrimitiveRoot.coe_units_iff.mpr hq
  have hq2r : (q : ℂ) ^ (2 * r) = 1 := by
    rw [pow_mul]
    exact hq'.pow_eq_one
  exact tetrahedralCoefficient_eq_printed r q hr hq2r hq' _ _ _ _ _ _ h₁ h₂ h₃ h₄
    T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ e₁ e₂ e₃ e₄ f₁ f₂ f₃

end TetrahedralGluing

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
