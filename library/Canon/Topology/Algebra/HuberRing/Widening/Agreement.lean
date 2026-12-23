import Canon.Topology.Algebra.HuberRing

namespace TopologicalRing

open Topology Pointwise

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The definition of a bounded subset as stated in the source: for every open neighbourhood `U`
of `0` there is an open neighbourhood `V` of `0` whose product set `V * S` lies in `U`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.3. -/
def IsBoundedPrinted (S : Set A) : Prop :=
  ∀ U : Set A, IsOpen U → (0 : A) ∈ U →
    ∃ V : Set A, IsOpen V ∧ (0 : A) ∈ V ∧ V * S ⊆ U

/-- A subset is bounded in the module's sense exactly when it is bounded in the printed sense:
for every open `U` containing `0` there is an open `V` containing `0` with `V * S ⊆ U`. -/
theorem isBounded_iff_isBoundedPrinted (S : Set A) :
    IsBounded S ↔ IsBoundedPrinted S := by
  constructor
  · intro h U hU h0
    obtain ⟨V, hV, hVS⟩ := h U (hU.mem_nhds h0)
    obtain ⟨W, hWV, hW, h0W⟩ := mem_nhds_iff.mp hV
    refine ⟨W, hW, h0W, ?_⟩
    rintro _ ⟨w, hw, s, hs, rfl⟩
    exact hVS w (hWV hw) s hs
  · intro h U hU
    obtain ⟨U', hU'U, hU', h0U'⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV, h0V, hVS⟩ := h U' hU' h0U'
    exact ⟨V, hV.mem_nhds h0V, fun v hv s hs => hU'U (hVS (Set.mul_mem_mul hv hs))⟩

/-- The module's boundedness, unfolded into the printed words: `S` is bounded iff for every open
`U` containing `0` there is an open `V` containing `0` with `V * S ⊆ U`. -/
theorem isBounded_iff_forall_isOpen (S : Set A) :
    IsBounded S ↔ ∀ U : Set A, IsOpen U → (0 : A) ∈ U →
      ∃ V : Set A, IsOpen V ∧ (0 : A) ∈ V ∧ V * S ⊆ U :=
  isBounded_iff_isBoundedPrinted S

end TopologicalRing
