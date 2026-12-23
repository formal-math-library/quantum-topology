/-
The generators of a free stabilisation of a pointed Heegaard diagram.
-/
import Canon.Published2.FreeStabilisation.Basic

/-!
# The generators of a free stabilisation

The two new circles of a free stabilisation meet in two points and meet no other circle.  So a
generator of the new diagram consists of a generator of the old one and of one of these two points.
-/

open Set Matrix FloerAnalysis HeegaardFloer

namespace Published2.FreeStabilisation

section Torus

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {A B : Fin (d + 1) → Set S}

private theorem cons_mem_torus {x : S} {s : SymmetricProductSpace S d} (hx : x ∈ A 0)
    (hs : s ∈ torus (A ∘ Fin.succ)) :
    (Sym.cons x s : SymmetricProductSpace S (d + 1)) ∈ torus A := by
  obtain ⟨p, hp, rfl⟩ := hs
  exact ⟨vecCons x p, Fin.cases hx hp, rfl⟩

private theorem exists_of_mem_torus {s : SymmetricProductSpace S (d + 1)} (hs : s ∈ torus A) :
    ∃ x ∈ A 0, ∃ t ∈ torus (A ∘ Fin.succ), s = (Sym.cons x t : Sym S (d + 1)) := by
  obtain ⟨p, hp, rfl⟩ := hs
  exact ⟨p 0, hp 0, SymmetricProductSpace.mk (p ∘ Fin.succ), ⟨_, fun i => hp i.succ, rfl⟩, rfl⟩

private theorem exists_mem_of_mem {s : SymmetricProductSpace S d} {C : Fin d → Set S}
    (hs : s ∈ torus C) {x : S} (hx : x ∈ (show Sym S d from s)) : ∃ i, x ∈ C i := by
  obtain ⟨p, hp, rfl⟩ := hs
  have h : x ∈ (List.Vector.ofFn p).toList := hx
  rw [List.Vector.toList_ofFn, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, hp i⟩

private theorem bijective_cons (hA : ∀ i : Fin d, Disjoint (A 0) (A i.succ))
    (hB : ∀ i : Fin d, Disjoint (A 0) (B i.succ)) :
    Function.Bijective fun x : ↥(torus (A ∘ Fin.succ) ∩ torus (B ∘ Fin.succ)) × ↥(A 0 ∩ B 0) =>
      (⟨Sym.cons x.2.1 x.1.1, cons_mem_torus x.2.2.1 x.1.2.1, cons_mem_torus x.2.2.2 x.1.2.2⟩ :
        ↥(torus A ∩ torus B)) := by
  constructor
  · rintro ⟨⟨s, hs⟩, x, hx⟩ ⟨⟨t, ht⟩, y, hy⟩ h
    have h1 : (Sym.cons x s : Sym S (d + 1)) = Sym.cons y t := congrArg Subtype.val h
    obtain rfl : x = y := by
      refine (Sym.mem_cons.1 (h1 ▸ Sym.mem_cons_self x _)).resolve_right fun h2 => ?_
      obtain ⟨i, hi⟩ := exists_mem_of_mem ht.1 h2
      exact disjoint_left.1 (hA i) hx.1 hi
    obtain rfl : s = t := (Sym.cons_inj_right x _ _).1 h1
    rfl
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := exists_of_mem_torus hs.1
    obtain ⟨y, hy, u, hu, h⟩ := exists_of_mem_torus hs.2
    have h1 : (Sym.cons x t : Sym S (d + 1)) = Sym.cons y u := h
    obtain rfl : x = y := by
      refine (Sym.mem_cons.1 (h1 ▸ Sym.mem_cons_self x _)).resolve_right fun h2 => ?_
      obtain ⟨i, hi⟩ := exists_mem_of_mem hu h2
      exact disjoint_left.1 (hB i) hx hi
    obtain rfl : t = u := (Sym.cons_inj_right x _ _).1 h1
    exact ⟨⟨⟨t, ht, hu⟩, x, hx, hy⟩, rfl⟩

end Torus

variable {D : PointedDiagram}

namespace NewPair

variable (P : NewPair D)

/-- The generator `x ⊗ θ` of the diagram `D` with a new pair of circles, for a generator `x` of `D`
and a common point `θ` of the two new circles: the unordered tuple of the points of `x` and of `θ`.

See more: zemke-link-cobordisms-functoriality p.120 -/
def tensor (x : D.Generator) (θ : ↥(range P.lower ∩ range P.upper)) : P.diagram.Generator :=
  ⟨(Sym.cons θ.1 x.1 : Sym D.Surface (D.d + 1)),
    cons_mem_torus (A := range ∘ P.diagram.lower) θ.2.1 x.2.1,
    cons_mem_torus (A := range ∘ P.diagram.upper) θ.2.2 x.2.2⟩

variable {P}

private theorem IsFree.disjoint (h : P.IsFree) (i : Fin D.d) :
    Disjoint (range P.lower) (range (D.lower i)) ∧ Disjoint (range P.lower) (range (D.upper i)) := by
  obtain ⟨-, φ, -, hφ, hd⟩ := h
  have hP : range P.lower ⊆ range φ := fun x hx => hφ (Or.inr (Or.inl hx))
  exact ⟨hd.mono hP fun x hx => Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩)),
    hd.mono hP fun x hx => Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩))⟩

/-- The **generators of a free stabilisation** of the diagram `D`: they are the `x ⊗ θ` for the
generators `x` of `D` and the two common points `θ` of the new circles, and different pairs give
different generators, since the new circles meet no other circle.

See more: zemke-link-cobordisms-functoriality p.120
Convention: the two common points are not told apart; the source calls them `θ⁺` and `θ⁻` by their relative grading. -/
noncomputable def generatorEquiv (h : P.IsFree) :
    D.Generator × ↥(range P.lower ∩ range P.upper) ≃ P.diagram.Generator :=
  Equiv.ofBijective (fun x => P.tensor x.1 x.2) <|
    bijective_cons (A := range ∘ P.diagram.lower) (B := range ∘ P.diagram.upper)
      (fun i => (h.disjoint i).1) fun i => (h.disjoint i).2

end NewPair

end Published2.FreeStabilisation
