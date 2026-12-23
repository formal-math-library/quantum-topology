import Canon.Lemmas.LabelledGraph.OfKnot
import Canon.Port.GreatWeb.Statements

/-!
# Great webs: proof
-/

namespace Knot.LabelledGraph

/-- A great web contains a Scharlemann cycle.

Route: the graph is read with Boolean signs (`LabelledGraph.ofKnot`) and handed to
`LabelledGraph.exists_scharlemann_cycle_of_inner`, whose proof takes a least pocket of faces
cut off by edges leaving by one label in place of the minimal disc of Gordon and Luecke. -/
theorem exists_isScharlemannCycle_of_greatWeb_proved {V F : Type*} [Finite V] [Finite F] {m : ℕ}
    [NeZero m] (Γ : LabelledGraph V m) (face : V × ZMod m → F) (hface : Γ.IsFaceMap face)
    (hsep : Γ.CyclesSeparate face) (hconn : ∀ c c', Γ.SameRegion face ∅ (face c) (face c'))
    {L : Set V} (hL : L.Nonempty) (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.vertexSign v = Γ.vertexSign w)
    {A : Set (V × ZMod m)} (hA : ∀ d ∈ A, Γ.partner d ∈ A) (hAL : ∀ d ∈ A, d.1 ∈ L)
    (hexit : {d : V × ZMod m | d.1 ∈ L ∧ d ∉ A}.ncard < m)
    (hgreat : ∀ c c' : V × ZMod m, c.1 ∉ L → c'.1 ∉ L → Γ.SameRegion face A (face c) (face c')) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → V) (i : ZMod m),
      Γ.IsScharlemannCycle face L v i := by
  obtain ⟨p, hp, v, i, h⟩ := _root_.LabelledGraph.exists_scharlemann_cycle_of_inner
    (Γ := _root_.LabelledGraph.ofKnot Γ) (reg := face)
    (_root_.LabelledGraph.ofKnot_cyclesSeparate hsep)
    (_root_.LabelledGraph.ofKnot_face_side hface)
    (fun c c' => _root_.LabelledGraph.reflTransGen_cross_univ_ofKnot (hconn c c'))
    hL (fun v hv w hw => (_root_.LabelledGraph.ofKnot_sign_eq_iff Γ v w).2 (hsign v hv w hw))
    hA hAL hexit
    fun c c' hc hc' => _root_.LabelledGraph.reflTransGen_cross_ofKnot_iff.2 (hgreat c c' hc hc')
  exact ⟨p, hp, v, i, hp.ne, hface, h.1, h.2.1,
    fun k => hsign _ (h.2.1 k) _ (h.2.1 0), h.2.2⟩

end Knot.LabelledGraph
