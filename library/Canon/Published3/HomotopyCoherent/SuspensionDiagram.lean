/-
The homotopy colimit of the suspension of a homotopy coherent diagram.
-/
import Canon.HomotopyCoherent.Hocolim
import Canon.Published3.HomotopyCoherent.SuspendedDiagram

/-!
# Homotopy colimits and suspensions

The homotopy colimit of the suspension of a homotopy coherent diagram of pointed spaces is the
reduced suspension of the homotopy colimit of the diagram.

## Main definition

* `Published3.hocolimSuspensionHomeomorph G`: the homeomorphism of the two spaces.
-/

universe v u w

open CategoryTheory HomotopyCoherentDiagram PointedTopCat

namespace Published3

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c}

/-- The point `(fₙ, …, f₁; t₁, …, tₙ; [a, s])` for a point `(fₙ, …, f₁; t₁, …, tₙ; a)` and a height
`s`. The single point `∗` of the disjoint union stays itself. -/
def suspendedCell (pt : ∀ c, X c) : HocolimCells X × unitInterval →
    HocolimCells fun c => (suspension.obj (PointedTopCat.of (X c) (pt c))).right
  | (.inl z, _) => .inl z
  | (.inr ⟨σ, t, a⟩, s) => .inr ⟨σ, t, Quot.mk _ (a, s)⟩

theorem continuous_suspendedCell : Continuous (suspendedCell pt) := by
  refine (Homeomorph.sumProdDistrib (X := PUnit) (Z := unitInterval)).symm.comp_continuous_iff'.1 ?_
  refine continuous_sum_dom.2 ⟨continuous_inl.comp continuous_fst, ?_⟩
  refine (Homeomorph.sigmaProdDistrib (Y := unitInterval)).symm.comp_continuous_iff'.1 ?_
  refine continuous_sigma fun σ => ?_
  have h : Continuous fun z : ((Fin σ.2.2.length → unitInterval) × X σ.1) × unitInterval =>
      (z.1.1, (Quot.mk _ (z.1.2, z.2) : (suspension.obj (.of (X σ.1) (pt σ.1))).right)) :=
    continuous_fst.fst.prodMk (continuous_quot_mk.comp (continuous_fst.snd.prodMk continuous_snd))
  exact continuous_inr.comp (continuous_sigmaMk.comp h)

/-- The base point of a space of the diagram gives the base point of the homotopy colimit. -/
theorem hocolim_mk_pt (G : HomotopyCoherentDiagram X pt) {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) : Hocolim.mk G p t (pt x) = (Hocolim G).pt :=
  Quot.sound (.inr (.inr (.inr (.inr (.inr ⟨x, y, p, t, rfl, rfl⟩)))))

theorem hocolim_mk_of_collapsed (G : HomotopyCoherentDiagram X pt) {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) {a : X x × unitInterval} (ha : SuspensionCollapsed (pt x) a) :
    Hocolim.mk (suspensionDiagram G) p t (Quot.mk _ a) = (Hocolim (suspensionDiagram G)).pt :=
  (congrArg (Hocolim.mk (suspensionDiagram G) p t) (Quot.sound ⟨ha, .inr (.inl rfl)⟩)).trans
    (hocolim_mk_pt _ p t)

/-- The identifications for the homotopy colimit of `G` give identifications for the homotopy
colimit of the suspension of `G`, at every height. -/
theorem mk_suspendedCell_eq (G : HomotopyCoherentDiagram X pt) {c c' : HocolimCells X}
    (h : HocolimRel G c c') (s : unitInterval) :
    (Quot.mk _ (suspendedCell pt (c, s)) : (Hocolim (suspensionDiagram G)).right) =
      Quot.mk _ (suspendedCell pt (c', s)) := by
  obtain ⟨x, y, q, t, a, rfl, rfl⟩ | ⟨w, x, y, z, p, f, q, t, a, rfl, rfl⟩ |
    ⟨w, x, y, z, p, f, q, t, a, ht, rfl, rfl⟩ | ⟨w, x, y, z, z', p, f, g, q, t, a, ht, rfl, rfl⟩ |
    ⟨x, y, z, p, f, t, a, ht, rfl, rfl⟩ | ⟨x, y, p, t, rfl, rfl⟩ := h
  · exact Quot.sound (.inl ⟨x, y, q, t, Quot.mk _ (a, s), rfl, rfl⟩)
  · exact Quot.sound (.inr (.inl ⟨w, x, y, z, p, f, q, t, Quot.mk _ (a, s), rfl, rfl⟩))
  · exact Quot.sound (.inr (.inr (.inl ⟨w, x, y, z, p, f, q, t, Quot.mk _ (a, s), ht, rfl, rfl⟩)))
  · exact Quot.sound (.inr (.inr (.inr (.inl
      ⟨w, x, y, z, z', p, f, g, q, t, Quot.mk _ (a, s), ht, rfl, rfl⟩))))
  · exact Quot.sound (.inr (.inr (.inr (.inr (.inl
      ⟨x, y, z, p, f, t, Quot.mk _ (a, s), ht, rfl, rfl⟩)))))
  · exact hocolim_mk_of_collapsed G p t (.inl rfl)

/-- All identifications for the homotopy colimit of the suspension of `G` arise in this way. -/
theorem exists_suspendedCell (G : HomotopyCoherentDiagram X pt)
    {c c' : HocolimCells fun c => (suspension.obj (PointedTopCat.of (X c) (pt c))).right}
    (h : HocolimRel (suspensionDiagram G) c c') : ∃ d d' s, HocolimRel G d d' ∧
      suspendedCell pt (d, s) = c ∧ suspendedCell pt (d', s) = c' := by
  obtain ⟨x, y, q, t, ⟨a, s⟩, rfl, rfl⟩ | ⟨w, x, y, z, p, f, q, t, ⟨a, s⟩, rfl, rfl⟩ |
    ⟨w, x, y, z, p, f, q, t, ⟨a, s⟩, ht, rfl, rfl⟩ |
    ⟨w, x, y, z, z', p, f, g, q, t, ⟨a, s⟩, ht, rfl, rfl⟩ |
    ⟨x, y, z, p, f, t, ⟨a, s⟩, ht, rfl, rfl⟩ | ⟨x, y, p, t, rfl, rfl⟩ := h
  · exact ⟨_, _, s, .inl ⟨x, y, q, t, a, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨_, _, s, .inr (.inl ⟨w, x, y, z, p, f, q, t, a, rfl, rfl⟩), rfl, rfl⟩
  · exact ⟨_, _, s, .inr (.inr (.inl ⟨w, x, y, z, p, f, q, t, a, ht, rfl, rfl⟩)), rfl, rfl⟩
  · exact ⟨_, _, s, .inr (.inr (.inr (.inl ⟨w, x, y, z, z', p, f, g, q, t, a, ht, rfl, rfl⟩))),
      rfl, rfl⟩
  · exact ⟨_, _, s, .inr (.inr (.inr (.inr (.inl ⟨x, y, z, p, f, t, a, ht, rfl, rfl⟩)))), rfl, rfl⟩
  · exact ⟨_, _, 0, .inr (.inr (.inr (.inr (.inr ⟨x, y, p, t, rfl, rfl⟩)))), rfl, rfl⟩

/-- The points `[(fₙ, …, f₁; t₁, …, tₙ; a), s]` of the reduced suspension of the homotopy colimit of
`G` for a sequence `p` of composable morphisms, as a function of the parameters and of `[a, s]`. -/
def suspendedFamily (G : HomotopyCoherentDiagram X pt) {x y : C} (p : Quiver.Path x y) :
    C((Fin p.length → unitInterval) × (suspension.obj (.of (X x) (pt x))).right,
      (suspension.obj (Hocolim G)).right) :=
  have h : Continuous (Sigma.mk (β := fun s : (Σ (x : C) (y : C), Quiver.Path x y) =>
    (Fin s.2.2.length → unitInterval) × X s.1) ⟨x, y, p⟩) := continuous_sigmaMk
  suspensionFamily (.of (X x) (pt x)) (Hocolim G) ⟨fun z => Hocolim.mk G p z.1 z.2,
    continuous_quot_mk.comp (continuous_inr.comp h)⟩ (hocolim_mk_pt G p)

/-- **The homotopy colimit commutes with the reduced suspension**: the homeomorphism from the
reduced suspension of the homotopy colimit of a homotopy coherent diagram `G` to the homotopy
colimit of the suspension of `G`. It sends `[(fₙ, …, f₁; t₁, …, tₙ; a), s]` to
`(fₙ, …, f₁; t₁, …, tₙ; [a, s])`.

See more: standard notion (homotopy colimits of pointed spaces commute with the reduced suspension) -/
def hocolimSuspensionHomeomorph (G : HomotopyCoherentDiagram X pt) :
    (suspension.obj (Hocolim G)).right ≃ₜ (Hocolim (suspensionDiagram G)).right :=
  have hc (d : HocolimCells X) (s : unitInterval) :
      Sum.elim (fun _ => (suspension.obj (Hocolim G)).pt) (fun z => suspendedFamily G z.1.2.2 z.2)
        (suspendedCell pt (d, s)) = Quot.mk _ (Quot.mk _ d, s) := by
    obtain _ | _ := d
    · exact Quot.sound ⟨.inr (.inl rfl), .inl rfl⟩
    · rfl
  { toFun := Quot.lift (fun z => Quot.lift (fun c => Quot.mk _ (suspendedCell pt (c, z.2)))
      (fun _ _ h => mk_suspendedCell_eq G h z.2) z.1) (by
        have h : ∀ z : (Hocolim G).right × unitInterval, SuspensionCollapsed (Hocolim G).pt z →
            Quot.lift (fun c => Quot.mk _ (suspendedCell pt (c, z.2)))
              (fun _ _ h => mk_suspendedCell_eq G h z.2) z.1 =
                (Hocolim (suspensionDiagram G)).pt := by
          rintro ⟨z, s⟩ (rfl | hs)
          · rfl
          · obtain ⟨_ | ⟨⟨x, y, p⟩, t, a⟩⟩ := z
            · rfl
            · exact hocolim_mk_of_collapsed G p t (.inr hs)
        exact fun z z' hz => (h z hz.1).trans (h z' hz.2).symm)
    invFun := Quot.lift (Sum.elim (fun _ => (suspension.obj (Hocolim G)).pt)
      fun z => suspendedFamily G z.1.2.2 z.2) (by
        intro c c' h
        obtain ⟨d, d', s, h', rfl, rfl⟩ := exists_suspendedCell G h
        exact (hc d s).trans ((congrArg (fun z => Quot.mk _ (z, s)) (Quot.sound h')).trans
          (hc d' s).symm))
    left_inv := by
      rintro ⟨⟨c⟩, s⟩
      exact hc c s
    right_inv := by
      rintro ⟨_ | ⟨σ, t, ⟨a⟩⟩⟩ <;> rfl
    continuous_toFun := continuous_quot_lift _
      ((isQuotientMap_quot_mk (r := HocolimRel G)).continuous_lift_prod_left
        (continuous_quot_mk.comp continuous_suspendedCell))
    continuous_invFun := continuous_quot_lift _
      (continuous_const.sumElim (continuous_sigma fun σ => (suspendedFamily G σ.2.2).continuous)) }

end Published3
