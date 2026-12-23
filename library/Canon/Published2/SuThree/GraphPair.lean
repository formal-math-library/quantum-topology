import Canon.Lemmas.Links2.SuThree.Levels
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The pair of principal graphs of `su(3)` at level `k`

The contragredient of the representation of `su(3)` with label `(a, b)` has the label `(b, a)`.  It
gives the duality between the bimodules of the subfactor of `su(3)` at level `k`.

## Main definitions

* `Published2.SuThree.conjugate`: the label of the contragredient.
* `Published2.SuThree.graphPair`: the pair of principal graphs with its dual data.
-/

namespace Published2.SuThree

variable {k : ℕ}

/-- The contragredient `(b, a)` of a label `(a, b)` of triality `0`.  A label of triality `1`, whose
contragredient is not a vertex, is left as it is. -/
def conjugate (l : Vertex k) : Vertex k :=
  if h : (l.1.1.val + 2 * l.1.2.val) % 3 = 0 then
    ⟨l.1.swap, by rw [Prod.fst_swap, Prod.snd_swap]; have := l.2.1; omega⟩ else l

/-- The contragredient of the contragredient. -/
theorem conjugate_conjugate (l : Vertex k) : conjugate (conjugate l) = l := by
  by_cases h : (l.1.1.val + 2 * l.1.2.val) % 3 = 0
  · have h' : (l.1.2.val + 2 * l.1.1.val) % 3 = 0 := by omega
    simp [conjugate, h, h']
  · simp [conjugate, h]

/-- A label and its contragredient have the same level. -/
theorem level_conjugate (l : Vertex k) : level (conjugate l) = level l := by
  by_cases h : (l.1.1.val + 2 * l.1.2.val) % 3 = 0
  · simp only [conjugate, h, dite_true, level, Prod.fst_swap, Prod.snd_swap]
    omega
  · simp [conjugate, h]

/-- The pair of principal graphs of the subfactor of `su(3)` at level `k` with its dual data.  Both
graphs are `Published2.SuThree.principalGraph k`.  An even vertex `(a, b)` has the dual `(b, a)` in
the same graph, and an odd vertex is dual to the vertex with the same label in the other graph.

See more: amp-classification-subfactors-index p.75
Convention: an odd vertex `(a, b)` of the dual principal graph stands for the representation `(b, a)`; the page has the case `k = 4`. -/
def graphPair (k : ℕ) : PrincipalGraphPair (Vertex k) (Vertex k) where
  principal := principalGraph k
  dualPrincipal := principalGraph k
  isConnected_principal := (isLevel_principalGraph k).isConnected
  isConnected_dualPrincipal := (isLevel_principalGraph k).isConnected
  depth_ne_principal _ _ := (isLevel_principalGraph k).depth_ne
  depth_ne_dualPrincipal _ _ := (isLevel_principalGraph k).depth_ne
  dual := Sum.elim (fun v => if Even (level v) then .inl (conjugate v) else .inr v)
    fun w => if Even (level w) then .inr (conjugate w) else .inl w
  dual_dual := by
    rintro (v | v) <;> by_cases h : Even (level v) <;>
      simp [h, level_conjugate, conjugate_conjugate]
  depth_dual := by
    rintro (v | v) <;> by_cases h : Even (level v) <;>
      simp [h, (isLevel_principalGraph k).depth_eq, level_conjugate]
  isLeft_dual_inl v := by
    rw [(isLevel_principalGraph k).mem_evenVertices]
    by_cases h : Even (level v) <;> simp [h]
  isRight_dual_inr w := by
    rw [(isLevel_principalGraph k).mem_evenVertices]
    by_cases h : Even (level w) <;> simp [h]

end Published2.SuThree
