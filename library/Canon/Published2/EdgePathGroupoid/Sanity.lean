/-
Tests for the edge-path groupoid.
-/
import Canon.Published2.EdgePathGroupoid
import Canon.Surface.CutSystem
import Canon.Surface.CutSystem.TwoComplex.Sanity
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for the edge-path groupoid

* Examples: the edge-path group of the circle, a triangle without two-cells, is infinite cyclic; in
  the disc any two edge paths with the same ends have one class; in the projective plane the loop
  has order two.
* Two edge paths have the same class exactly when they are homotopic, and a complex is connected and
  simply connected exactly when there is one class between any two vertices.
* Composition and inverses are given by concatenation and by reversal.
* In the complex of cut systems of a surface, the three moves of a triangle compose.
-/

namespace Published2.EdgePathGroupoidSanity

open CategoryTheory SimpleGraph SimpleGraph.WalkHomotopySanity Surface Surface.TwoComplexSanity

variable {V : Type*} {K : TwoComplex V} {u v w : V}

/-! ### Classes -/

/-- Two edge paths have the same class exactly when they are homotopic. -/
theorem mk_eq_mk_iff {p q : K.Walk u v} :
    EdgePathClass.mk p = EdgePathClass.mk q ↔ WalkHomotopic K.cells p q :=
  Quot.eq.trans (Equivalence.eqvGen_iff ⟨.refl, .symm, .trans⟩)

/-- Every class is that of an edge path. -/
theorem exists_mk_eq (c : EdgePathClass K u v) : ∃ p : K.Walk u v, EdgePathClass.mk p = c :=
  Quot.exists_rep c

/-- There is a class from `u` to `v` exactly when `v` can be reached from `u`. -/
theorem nonempty_iff_reachable : Nonempty (EdgePathClass K u v) ↔ K.Reachable u v :=
  ⟨fun ⟨c⟩ => let ⟨p, _⟩ := exists_mk_eq c; ⟨p⟩, fun ⟨p⟩ => ⟨.mk p⟩⟩

/-- A complex is connected and simply connected exactly when it has a vertex and there is one class
of edge paths between any two vertices. -/
theorem isSimplyConnectedWith_iff : K.IsSimplyConnectedWith K.cells ↔
    Nonempty V ∧ ∀ u v, Nonempty (Unique (EdgePathClass K u v)) := by
  constructor
  · refine fun h => ⟨h.1.nonempty, fun u v => ?_⟩
    obtain ⟨p⟩ := h.1.preconnected u v
    refine ⟨⟨⟨.mk p⟩, fun c => ?_⟩⟩
    obtain ⟨q, rfl⟩ := exists_mk_eq c
    exact mk_eq_mk_iff.2 (homotopic_of_isSimplyConnectedWith h q p)
  · rintro ⟨hV, h⟩
    refine ⟨⟨fun u v => ?_⟩, fun u p => mk_eq_mk_iff.1 ?_⟩
    · obtain ⟨i⟩ := h u v
      exact nonempty_iff_reachable.1 ⟨i.default⟩
    · obtain ⟨i⟩ := h u u
      exact (i.uniq _).trans (i.uniq _).symm

/-! ### Composition -/

/-- A morphism followed by another is given by the first path followed by the second. -/
theorem mk_comp_mk (p : K.Walk u v) (q : K.Walk v w) :
    (show (⟨u⟩ : EdgePathGroupoid K) ⟶ ⟨v⟩ from .mk p) ≫
      (show (⟨v⟩ : EdgePathGroupoid K) ⟶ ⟨w⟩ from .mk q) = EdgePathClass.mk (p.append q) :=
  rfl

/-- The inverse of a morphism is given by the path run backwards. -/
theorem inv_mk (p : K.Walk u v) :
    Groupoid.inv (show (⟨u⟩ : EdgePathGroupoid K) ⟶ ⟨v⟩ from .mk p) =
      EdgePathClass.mk p.reverse :=
  rfl

/-- The identity of a vertex is given by the path without edges. -/
theorem id_eq (v : V) : 𝟙 (⟨v⟩ : EdgePathGroupoid K) = EdgePathClass.mk .nil :=
  rfl

/-- The product of two classes of closed edge paths is the class of the first path followed by the
second. -/
theorem mk_mul_mk (p q : K.Walk v v) :
    (show EdgePathGroup K v from .mk p) * (show EdgePathGroup K v from .mk q) =
      EdgePathClass.mk (p.append q) :=
  rfl

/-- The edge-path groups of a connected and simply connected complex are trivial. -/
theorem subsingleton_group (h : K.IsSimplyConnectedWith K.cells) (v : V) :
    Subsingleton (EdgePathGroup K v) :=
  let ⟨i⟩ := (isSimplyConnectedWith_iff.1 h).2 v v
  ⟨fun c d => (i.uniq c).trans (i.uniq d).symm⟩

/-- The boundary of a two-cell is the neutral element of the edge-path group. -/
theorem mk_eq_one_of_mem {p : K.Walk v v} (hp : p ∈ K.cells v) :
    (show EdgePathGroup K v from .mk p) = 1 :=
  Quot.sound (.of_mem hp)

/-- If every closed path at a vertex bounds a two-cell, the edge-path group there is trivial. -/
theorem subsingleton_of_forall_mem (h : ∀ p : K.Walk v v, p ∈ K.cells v) :
    Subsingleton (EdgePathGroup K v) := by
  constructor
  rintro ⟨p⟩ ⟨q⟩
  exact (mk_eq_one_of_mem (h p)).trans (mk_eq_one_of_mem (h q)).symm

/-- The objects of the groupoid are the vertices. -/
theorem vertex_bijective : Function.Bijective (EdgePathGroupoid.vertex (K := K)) :=
  ⟨fun _ _ => EdgePathGroupoid.ext, fun v => ⟨⟨v⟩, rfl⟩⟩

/-! ### Examples -/

/-- The winding number of a closed edge path of the circle, as a homomorphism. -/
def windingHom : EdgePathGroup circle 0 →* Multiplicative ℤ where
  toFun := Quot.lift (fun p => .ofAdd (winding p)) fun _ _ h =>
    congrArg _ (winding_eq_of_homotopic (fun _ _ hc => hc.elim) h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact congrArg Multiplicative.ofAdd (winding_append p q)

/-- Closed edge paths of the circle that wind equally often have one class. -/
theorem windingHom_injective : Function.Injective windingHom := by
  rintro ⟨p⟩ ⟨q⟩ h
  exact mk_eq_mk_iff.2 ((walkHomotopic_empty_iff p q).2 h)

/-- The winding of an edge path of the triangle from `u` to `v` is `v - u` modulo three. -/
theorem exists_winding_eq {u v : Fin 3} (p : (⊤ : SimpleGraph (Fin 3)).Walk u v) :
    ∃ k : ℤ, winding p = v.val - u.val + 3 * k := by
  induction p with
  | nil => exact ⟨0, by simp [winding]⟩
  | @cons a b c h p ih =>
    obtain ⟨k, hk⟩ := ih
    have key : ∀ a b : Fin 3, a ≠ b →
        ∃ j ∈ ({-1, 0, 1} : Finset ℤ), step a b = (b.val : ℤ) - a.val + 3 * j := by decide
    obtain ⟨j, -, hj⟩ := key a b h.ne
    exact ⟨j + k, by rw [winding, hj, hk]; ring⟩

/-- Example. The edge-path group of the circle is infinite cyclic, generated by the loop. -/
theorem exists_mulEquiv_circle :
    ∃ e : Multiplicative ℤ ≃* EdgePathGroup circle 0, e (.ofAdd 1) = EdgePathClass.mk loop := by
  let c : EdgePathGroup circle 0 := EdgePathClass.mk loop
  have hc : windingHom c = .ofAdd 3 := by decide
  have hn (n : Multiplicative ℤ) : windingHom (zpowersHom _ c n) = .ofAdd (3 * n.toAdd) := by
    rw [zpowersHom_apply, map_zpow, hc, ← ofAdd_zsmul, smul_eq_mul, mul_comm]
  refine ⟨MulEquiv.ofBijective (zpowersHom _ c) ⟨fun m n h => ?_, fun d => ?_⟩, ?_⟩
  · have := congrArg windingHom h
    rw [hn, hn] at this
    exact Multiplicative.toAdd.injective (mul_left_cancel₀ three_ne_zero this)
  · obtain ⟨p⟩ := d
    obtain ⟨k, hk⟩ := exists_winding_eq p
    refine ⟨.ofAdd k, windingHom_injective ((hn _).trans ?_)⟩
    exact congrArg Multiplicative.ofAdd (by simpa using hk.symm)
  · exact zpow_one c

/-- Example. The triangle without two-cells has an automorphism that is not the identity. -/
theorem not_subsingleton_hom :
    ¬ Subsingleton ((⟨0⟩ : EdgePathGroupoid (⟨⊤, fun _ => ∅⟩ : TwoComplex (Fin 3))) ⟶ ⟨0⟩) :=
  fun h => not_walkHomotopic_loop <|
    mk_eq_mk_iff.1 (h.elim (EdgePathClass.mk loop) (EdgePathClass.mk .nil))

/-- Example. In the disc there is one class of edge paths between any two vertices. -/
theorem nonempty_unique_disc (u v : Fin 3) : Nonempty (Unique (EdgePathClass disc u v)) :=
  (isSimplyConnectedWith_iff.1 isSimplyConnectedWith_disc).2 u v

/-- Example. In the projective plane the loop is an element of order two. -/
theorem orderOf_loop : orderOf (show EdgePathGroup projectivePlane 0 from .mk loop) = 2 := by
  refine orderOf_eq_prime (Quot.sound ?_) fun h => ?_
  · exact not_isSimplyConnectedWith_projectivePlane.2
  · have hF : ∀ u, ∀ c ∈ doubleCell u, (6 : ℤ) ∣ winding c := by
      intro u c (hc : c.support = _)
      obtain rfl : u = 0 := (List.cons.inj ((Walk.cons_tail_support c).trans
        (hc.trans (Walk.cons_tail_support _).symm))).1
      rw [Walk.ext_support hc]
      decide
    exact absurd (dvd_winding_sub_of_homotopic hF (mk_eq_mk_iff.1 h)) (by decide)

/-! ### The complex of cut systems -/

/-- In the complex of cut systems of a surface, with the simple moves as edges and with two-cells
along the triangles, squares and pentagons, two sides of a triangle of simple moves compose to
the third side. -/
theorem comp_eq_of_isTriangle {X : Type*} [TopologicalSpace X] {g : ℕ} {s t u : CutSystem X g}
    (h : CutSystem.IsTriangle s t u) :
    let K : TwoComplex (CutSystem X g) :=
      { toSimpleGraph :=
          { Adj := CutSystem.IsSimpleMove
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨CutSystem.not_isSimpleMove_self⟩ }
        cells := fun s =>
          {p | (∃ t u, CutSystem.IsTriangle s t u ∧ p.support = [s, t, u, s]) ∨
            (∃ t u v, CutSystem.IsSquare s t u v ∧ p.support = [s, t, u, v, s]) ∨
            ∃ w : Fin 5 → CutSystem X g, CutSystem.IsPentagon w ∧ w 0 = s ∧
              p.support = List.ofFn w ++ [s]} }
    ∀ (hst : K.Adj s t) (htu : K.Adj t u) (hsu : K.Adj s u),
      (EdgePathClass.mk (K := K) hst.toWalk).comp (.mk htu.toWalk) = .mk hsu.toWalk :=
  fun _ _ _ => Quot.sound <| .of_append_reverse_nil <| .of_mem <| Or.inl ⟨t, u, h, rfl⟩

end Published2.EdgePathGroupoidSanity
