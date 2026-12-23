/-
Tests of the tetrahedra around an edge of a triangulation and of the stellar move on this edge.
-/
import Canon.Published2.GluingPattern.Basic.Sanity
import Canon.Published2.GluingPattern.EdgeRing
import Canon.Published2.GluingPattern.Stellar
import Canon.Published2.SimplicialComplex.Generated
import Canon.SimplicialComplex.Stellar

/-!
# Tests of the star of an edge

* The ring is glued from the tetrahedra over the sides of a polygon with a common axis.  After the
  stellar move a new vertex is on the axis, and the boundary is the same.
* The ring of three tetrahedra is the bipyramid of three tetrahedra, and that of one tetrahedron is
  the folded tetrahedron.
* In a simplicial complex the move is the stellar subdivision.
-/

namespace Published2.GluingPattern.EdgeRingSanity

open Function

variable {n : ℕ} [NeZero n]

/-- Property. The ring is glued from the joins of the sides of a polygon, which has the vertices
`Sum.inr j`, with an axis, which has the ends `Sum.inl a`. -/
theorem ring_vertex {f g : Fin n × Fin 4} (h : (ring n).partner (.inl f) = .inl g) {c : Fin 4}
    (hc : c ≠ f.2) :
    ![Sum.inl 0, Sum.inl 1, Sum.inr g.1, Sum.inr (g.1 + 1)] ((ring n).vertexMap (.inl f) c) =
      ![Sum.inl (0 : Fin 2), Sum.inl 1, Sum.inr f.1, Sum.inr (f.1 + 1)] c := by
  obtain ⟨j, l⟩ := f
  fin_cases l <;> simp [ring] at h hc <;> subst h <;> fin_cases c <;> simp [ring] at hc ⊢ <;> rfl

/-- Property. The subdivision has the same boundary as the ring: names of the vertices that are
respected by the gluings of the ring are also respected after the move, for every name `x` of the
new vertex. -/
theorem edgeStar_vertex {V : Type} {v : Fin n → Fin 4 → V} {w : Fin n × Fin 2 → Fin 4 → V}
    (h : ∀ f c, c ≠ apex f → Sum.elim (fun g => v g.1) w ((ring n).partner f)
      ((ring n).vertexMap f c) = Sum.elim (fun g => v g.1) w f c) (x : V)
    (f : ((Fin n × Fin 2) × Fin 4) ⊕ (Fin n × Fin 2)) (c : Fin 4) (hc : c ≠ apex f) :
    Sum.elim (fun g => update (v g.1.1) (g.1.2.castAdd 2) x) w ((edgeStar n).partner f)
      ((edgeStar n).vertexMap f c) =
      Sum.elim (fun g => update (v g.1.1) (g.1.2.castAdd 2) x) w f c := by
  have h₀ (j : Fin n) (c : Fin 4) (hc : c ≠ 0) : w (j, 0) (Equiv.swap 0 3 c) = v j c :=
    h (.inl (j, 0)) c hc
  have h₁ (j : Fin n) (c : Fin 4) (hc : c ≠ 1) : w (j, 1) (Equiv.swap 1 3 c) = v j c :=
    h (.inl (j, 1)) c hc
  have h₂ (j : Fin n) (c : Fin 4) (hc : c ≠ 2) : v (j + 1) (Equiv.swap 2 3 c) = v j c :=
    h (.inl (j, 2)) c hc
  have h₃ (j : Fin n) (c : Fin 4) (hc : c ≠ 3) : v (j - 1) (Equiv.swap 2 3 c) = v j c :=
    h (.inl (j, 3)) c hc
  have h₄ (j : Fin n) (a : Fin 2) (c : Fin 4) (hc : c ≠ 3) :
      v j (Equiv.swap (a.castAdd 2) 3 c) = w (j, a) c :=
    h (.inr (j, a)) c hc
  rcases f with ⟨⟨j, a⟩, l⟩ | ⟨j, a⟩
  · fin_cases a <;> fin_cases l <;> fin_cases c <;>
      first
      | exact absurd rfl hc
      | rfl
      | exact h₀ j _ (by decide)
      | exact h₁ j _ (by decide)
      | exact h₂ j _ (by decide)
      | exact h₃ j _ (by decide)
  · fin_cases a <;> fin_cases c <;>
      first
      | exact absurd rfl hc
      | exact h₄ j _ _ (by decide)

/-! ### Rings of one and of three tetrahedra -/

/-- Two gluing patterns are the same up to the names of the tetrahedra, of the boundary triangles
and of their vertices. -/
def IsIso {τ β τ' β' : Type} (P : GluingPattern τ β) (Q : GluingPattern τ' β') : Prop :=
  ∃ (e : τ ≃ τ') (b : β ≃ β') (s : τ → Equiv.Perm (Fin 4)) (r : β → Equiv.Perm (Fin 4)),
    ∀ f, Q.partner (Sum.map (fun g => (e g.1, s g.1 g.2)) b f) =
        Sum.map (fun g => (e g.1, s g.1 g.2)) b (P.partner f) ∧
      Q.vertexMap (Sum.map (fun g => (e g.1, s g.1 g.2)) b f) * Sum.elim (fun g => s g.1) r f =
        Sum.elim (fun g => s g.1) r (P.partner f) * P.vertexMap f

/-- Link. The ring of three tetrahedra is what the 2-3 move puts in. -/
theorem isIso_threeBipyramid : IsIso (ring 3) threeBipyramid := by
  let s : Fin 3 → Equiv.Perm (Fin 4) :=
    ![⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
      ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, Equiv.swap 0 3]
  refine ⟨Equiv.addRight 2, ((Equiv.addRight 2).prodCongr Fin.revPerm).trans (Equiv.prodComm _ _),
    s, fun b => threeBipyramid.vertexMap (.inl (b.1 + 2, s b.1 (b.2.castAdd 2))) * s b.1 *
      Equiv.swap (b.2.castAdd 2) 3, ?_⟩
  decide +kernel

/-- Link. The ring of one tetrahedron is a tetrahedron with two faces folded together. -/
theorem isIso_folded : IsIso (ring 1) BasicSanity.folded :=
  ⟨Equiv.ofUnique _ _, Equiv.uniqueProd _ _, 1, 1, by decide +kernel⟩

/-! ### Simplicial complexes -/

/-- A function on the integers modulo `n` that is the same at `j` and at `j + 1` is constant. -/
private theorem eq_zero_of_add_one {V : Type} {k : Fin n → V} (h : ∀ j, k (j + 1) = k j)
    (j : Fin n) : k j = k 0 := by
  obtain ⟨i, hi⟩ := j
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (congrArg k (Fin.ext (Fin.val_add_one_of_lt' (i := ⟨i, _⟩) hi).symm)).trans
      ((h _).trans (ih (by lia)))

open SimplicialComplex in
/-- Link. In a simplicial complex the move is the stellar subdivision: if the vertices of the
tetrahedra of `ring n` are `v` and those of `edgeStar n` are `u`, with the same vertices `w` of the
boundary triangles, then the tetrahedra of `edgeStar n` generate the stellar subdivision at the
common edge. -/
theorem stellarSubdivisionB_eq {V : Type} [DecidableEq V] {v : Fin n → Fin 4 → V}
    {u w : Fin n × Fin 2 → Fin 4 → V} (hv : ∀ j, Injective (v j))
    (h : ∀ f c, c ≠ apex f → Sum.elim (fun g => v g.1) w ((ring n).partner f)
      ((ring n).vertexMap f c) = Sum.elim (fun g => v g.1) w f c)
    (h' : ∀ f c, c ≠ apex f → Sum.elim (fun g => u g.1) w ((edgeStar n).partner f)
      ((edgeStar n).vertexMap f c) = Sum.elim (fun g => u g.1) w f c) :
    (generatedBy (Set.range fun j => Finset.univ.image (v j))).stellarSubdivisionB
      {v 0 0, v 0 1} (u 0 0) = generatedBy (Set.range fun t => Finset.univ.image (u t)) := by
  have hend (a : Fin 2) (j : Fin n) : v j (a.castAdd 2) = v 0 (a.castAdd 2) := by
    refine eq_zero_of_add_one (k := fun j => v j (a.castAdd 2)) (fun j => ?_) j
    fin_cases a
    · exact h (.inl (j, 2)) 0 (show (0 : Fin 4) ≠ 2 by decide)
    · exact h (.inl (j, 2)) 1 (show (1 : Fin 4) ≠ 2 by decide)
  have hnew (a : Fin 2) (j : Fin n) : u (j, a) (a.castAdd 2) = u 0 0 := by
    have h₀ : ∀ j, u (j, 0) 0 = u 0 0 := eq_zero_of_add_one (k := fun j => u (j, 0) 0) fun j =>
      h' (.inl ((j, 0), 2)) 0 (show (0 : Fin 4) ≠ 2 by decide)
    fin_cases a
    · exact h₀ j
    · exact (h' (.inl ((j, 0), 1)) 0 (show (0 : Fin 4) ≠ 1 by decide)).trans (h₀ j)
  have hold (a : Fin 2) (j : Fin n) (c : Fin 4) (hc : c ≠ a.castAdd 2) : u (j, a) c = v j c := by
    have hc' : Equiv.swap (a.castAdd 2) 3 c ≠ 3 := fun h =>
      hc ((Equiv.injective _) (h.trans (Equiv.swap_apply_left _ _).symm))
    have h₁ := (h' (.inr (j, a)) _ hc').trans (h (.inr (j, a)) _ hc').symm
    change u (j, a) (Equiv.swap _ 3 _) = v j (Equiv.swap _ 3 _) at h₁
    rwa [Equiv.swap_apply_self] at h₁
  have hedge (t : Finset V) : ¬ {v 0 0, v 0 1} ⊆ t ↔ ∃ a : Fin 2, v 0 (a.castAdd 2) ∉ t := by
    rw [Fin.exists_fin_two, Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or]
    rfl
  have hW (j : Fin n) (a : Fin 2) (y : V) :
      y ∈ Finset.univ.image (u (j, a)) ↔ y = u 0 0 ∨ ∃ c ≠ a.castAdd 2, v j c = y := by
    rw [Finset.mem_image, ← hnew a j]
    constructor
    · rintro ⟨c, -, rfl⟩
      by_cases hc : c = a.castAdd 2
      · exact .inl (hc ▸ rfl)
      · exact .inr ⟨c, hc, (hold a j c hc).symm⟩
    · rintro (rfl | ⟨c, hc, rfl⟩)
      · exact ⟨_, Finset.mem_univ _, rfl⟩
      · exact ⟨c, Finset.mem_univ _, hold a j c hc⟩
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  constructor
  · rintro (⟨⟨ht, _, ⟨j, rfl⟩, htj⟩, hpq⟩ | ⟨hxt, hpq, _, _, ⟨j, rfl⟩, htj⟩)
    · obtain ⟨a, ha⟩ := (hedge t).1 hpq
      refine ⟨ht, _, ⟨(j, a), rfl⟩, fun y hy => (hW _ _ _).2 (.inr ?_)⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (htj hy)
      refine ⟨c, ?_, rfl⟩
      rintro rfl
      exact ha (hend a j ▸ hy)
    · obtain ⟨a, ha⟩ := (hedge _).1 hpq
      refine ⟨⟨_, hxt⟩, _, ⟨(j, a), rfl⟩, fun y hy => (hW _ _ _).2 ?_⟩
      by_cases hyx : y = u 0 0
      · exact .inl hyx
      have hy' := Finset.mem_erase.2 ⟨hyx, hy⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (htj (Finset.mem_union_left _ hy'))
      refine .inr ⟨c, ?_, rfl⟩
      rintro rfl
      exact ha (hend a j ▸ hy')
  · rintro ⟨ht, _, ⟨⟨j, a⟩, rfl⟩, htj⟩
    have hsub : t.erase (u 0 0) ⊆ (Finset.univ.image (v j)).erase (v 0 (a.castAdd 2)) := by
      intro y hy
      obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
      obtain ⟨c, hc, rfl⟩ := ((hW _ _ _).1 (htj hy)).resolve_left hyx
      rw [← hend a j]
      exact Finset.mem_erase.2 ⟨(hv j).ne hc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have ha : ¬ {v 0 0, v 0 1} ⊆ t.erase (u 0 0) :=
      (hedge _).2 ⟨a, fun h => (Finset.mem_erase.1 (hsub h)).1 rfl⟩
    by_cases hxt : u 0 0 ∈ t
    · refine .inr ⟨hxt, ha, ⟨v 0 0, by simp⟩, _, ⟨j, rfl⟩, Finset.union_subset
        (hsub.trans (Finset.erase_subset _ _)) ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, hend 0 j⟩,
        Finset.mem_image.2 ⟨1, Finset.mem_univ _, hend 1 j⟩⟩
    · rw [Finset.erase_eq_of_notMem hxt] at hsub ha
      exact .inl ⟨⟨ht, _, ⟨j, rfl⟩, hsub.trans (Finset.erase_subset _ _)⟩, ha⟩

end Published2.GluingPattern.EdgeRingSanity
