/-
The Khovanov complex of a link diagram as the flattened complex of the two smoothings of a crossing.
-/
import Canon.Lemmas.Khovanov.SaddleMap

/-!
# The Khovanov complex at one crossing

Khovanov's bracket `⟦D⟧` of a link diagram `D` obeys a rule that lifts the rule of the Kauffman
bracket at a crossing `c`: it is the single complex made of the double complex
`0 → ⟦D₀⟧ → ⟦D₁⟧{1} → 0`, where `D₀` and `D₁` are the diagrams with the `0`-smoothing and with the
`1`-smoothing at `c`.  So it is a mapping cone of the map `d` in the middle.

## Main definitions

* `Published3.crossingSplitting R D c i j`: the chains of `D` of height `i` and degree `j` as the
  direct sum of chains of `D₀` and of `D₁`;
* `Published3.crossingDifferential R D c`: the map `d`, from the chains of `D₀` to those of `D₁`.
-/

namespace Published3

open Diagram KhovanovB

variable (R : Type*) [CommRing R] (D : PD) (c : D.Crossing)

/-- The part over the smoothing `e` at `c` of a homogeneous chain of `D` is homogeneous. -/
theorem resolvePart_mem_bracketPiece {e : Bool} {i j : ℤ} {f : EnhancedState D → R}
    (hf : f ∈ bracketPiece R D (i + if e = true then 1 else 0) (j + if e = true then 1 else 0)) :
    resolvePart R D c e f ∈ bracketPiece R (D.resolve c e) i j := by
  intro x hx
  rw [resolvePart_apply] at hx
  obtain ⟨h1, h2⟩ := hf _ hx
  rw [x.height_lift] at h1
  rw [x.qDegree_lift] at h2
  exact ⟨add_right_cancel h1, add_right_cancel h2⟩

/-- The chain group of the Khovanov bracket of `D` in the height `i` and the degree `j`, split at
the crossing `c`: it is the direct sum of the chain group of the `0`-smoothing `D₀` of `c` in the
same height and degree and of the chain group of the `1`-smoothing `D₁` in the height `i - 1` and
the degree `j - 1`, because the smoothing of `c` no longer counts in `D₁`.  This is the equality of
chain groups in the rule `⟦D⟧ = F (0 → ⟦D₀⟧ → ⟦D₁⟧{1} → 0)`, where `F` takes the single complex of a
double complex.  The two components of a chain are its coefficients at the enhanced states with the
`0`-smoothing and with the `1`-smoothing at `c`, and no sign enters.

See more: bar-natan-khovanov-2002 p.2 -/
def crossingSplitting (i j : ℤ) :
    bracketPiece R D i j ≃ₗ[R]
      bracketPiece R (D.resolve c false) i j ×
        bracketPiece R (D.resolve c true) (i - 1) (j - 1) where
  toFun f :=
    (⟨resolvePart R D c false f, resolvePart_mem_bracketPiece R D c (by simp)⟩,
      ⟨resolvePart R D c true f, resolvePart_mem_bracketPiece R D c (by simp)⟩)
  invFun p :=
    ⟨resolveIncl R D c false p.1 + resolveIncl R D c true p.2, Submodule.add_mem _
      (by simpa using (resolveIncl_mem_bracketPiece_iff R p.1.1 i j).2 p.1.2)
      (by simpa using (resolveIncl_mem_bracketPiece_iff R p.2.1 (i - 1) (j - 1)).2 p.2.2)⟩
  map_add' f g := by
    ext x <;> simp
  map_smul' r f := by
    ext x <;> simp
  left_inv f := by
    ext S
    show resolveIncl R D c false (resolvePart R D c false f) S +
      resolveIncl R D c true (resolvePart R D c true f) S = f.1 S
    rw [resolveIncl_apply, resolveIncl_apply]
    cases hS : S.state c
    · rw [if_pos rfl, if_neg Bool.false_ne_true, add_zero, resolvePart_apply_restrict R _ hS]
    · rw [if_pos rfl, if_neg Bool.false_ne_true.symm, zero_add, resolvePart_apply_restrict R _ hS]
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_))
    · show resolvePart R D c false (resolveIncl R D c false p.1 + resolveIncl R D c true p.2) x = _
      rw [resolvePart_apply, Pi.add_apply, resolveIncl_apply_lift,
        resolveIncl_apply_of_ne R _ (by rw [x.lift_state_self]; exact Bool.false_ne_true), add_zero]
    · show resolvePart R D c true (resolveIncl R D c false p.1 + resolveIncl R D c true p.2) x = _
      rw [resolvePart_apply, Pi.add_apply, resolveIncl_apply_lift,
        resolveIncl_apply_of_ne R _ (by rw [x.lift_state_self]; exact Bool.false_ne_true.symm),
        zero_add]

/-- The map `d` in the rule `⟦D⟧ = F (0 → ⟦D₀⟧ → ⟦D₁⟧{1} → 0)` of the Khovanov bracket at the
crossing `c` of `D`, from the chains of the `0`-smoothing `D₀` of `c` to the chains of the
`1`-smoothing `D₁`.  It is the part of the Khovanov differential of `D` that changes the smoothing
of `c` from `0` to `1`: a chain of `D₀` is taken as a chain of `D`, the differential of `D` is
applied, and of the result the part over the enhanced states with the `1`-smoothing at `c` is kept.
So where the change joins two circles their labels are multiplied, where it splits a circle the
label goes to its coproduct, and each edge of the cube of smoothings keeps the sign that it has in
the differential of `D`.

See more: bar-natan-khovanov-2002 p.2 -/
def crossingDifferential :
    (EnhancedState (D.resolve c false) → R) →ₗ[R] (EnhancedState (D.resolve c true) → R) :=
  resolvePart R D c true ∘ₗ differential R D ∘ₗ resolveIncl R D c false

end Published3
