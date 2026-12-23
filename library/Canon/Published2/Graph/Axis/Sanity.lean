import Canon.Lemmas.Links2.Graph.Axis
import Canon.Lemmas.Links2.Graph.Line
import Canon.Published2.Graph.Action.Sanity
import Canon.Published2.Graph.Axis

/-!
# Tests for the axis of a hyperbolic automorphism of a tree

* A translation of the line by `k > 0` has the line as its axis, with the translation length `k`.
* An element that fixes no vertex and inverts no edge has an axis, and an element that fixes a
  vertex has none.
* The vertices of the axis are those which the element moves the least.
* The axis is unique up to a shift of the numbers of its edges.
-/

namespace Published2.Graph.AxisSanity

variable {V L G : Type*} [Group G] [MulAction G V] [MulAction G L] {Γ : LinkGraph V L} {g : G}
  {ℓ : ℕ} {a : ℤ → L}

/-- Example. The translation of the line by `k > 0` has the line as its axis. -/
theorem isAxis_line {k : ℕ} (hk : 0 < k) :
    IsAxis line (Multiplicative.ofAdd (k : ℤ)) k Sum.inl where
  toIsTree := isTree_line
  toIsAction := ActionSanity.isEdgeFreeTree_line.toIsAction
  source_succ _ := rfl
  succ_ne_reverse _ := Sum.inl_ne_inr
  length_pos := hk
  smul_eq n := congrArg Sum.inl (add_comm (k : ℤ) n)

/-- Non-example. An element that fixes a vertex has no axis. -/
theorem smul_ne (h : IsAxis Γ g ℓ a) (x : V) : g • x ≠ x := fun hx =>
  h.length_pos.not_ge (h.length_le (p := []) hx.symm).1

/-- Property. An element of a group that acts on a tree without inversions has an axis exactly when
it fixes no vertex. -/
theorem exists_isAxis_iff (hΓ : IsTree Γ) (hG : ActsWithoutInversions G Γ) :
    (∃ (ℓ : ℕ) (a : ℤ → L), IsAxis Γ g ℓ a) ↔ ∀ x : V, g • x ≠ x :=
  ⟨fun ⟨_, _, h⟩ => smul_ne h, exists_isAxis hΓ hG⟩

/-- Property. No vertex is moved by less than the translation length. -/
theorem length_le (h : IsAxis Γ g ℓ a) {x : V} {p : List L} (hp : IsEdgePath Γ x p (g • x)) :
    ℓ ≤ p.length :=
  (h.length_le hp).1

/-- Property. The vertices of the axis are those which are moved by the translation length. -/
theorem exists_length_eq_iff (h : IsAxis Γ g ℓ a) {x : V} :
    (∃ p, IsEdgePath Γ x p (g • x) ∧ p.length = ℓ) ↔ ∃ n, Γ.source (a n) = x :=
  h.exists_length_eq_iff

/-- Property. Two axes of an element have the same translation length and differ by a shift. -/
theorem eq_add {ℓ' : ℕ} {b : ℤ → L} (h : IsAxis Γ g ℓ a) (h' : IsAxis Γ g ℓ' b) :
    ℓ' = ℓ ∧ ∃ k, ∀ n, b n = a (n + k) :=
  h.eq_add h'

end Published2.Graph.AxisSanity
