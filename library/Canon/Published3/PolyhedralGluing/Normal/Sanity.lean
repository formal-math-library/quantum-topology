import Canon.Lemmas.Links3.PolyhedralGluing.DiscExamples
import Canon.Lemmas.Links3.PolyhedralGluing.LensSpace
import Canon.Lemmas.Links3.PolyhedralGluing.OneCrossing
import Canon.Published3.PolyhedralGluing.Normal
import Canon.Published3.PolyhedralGluing.Truncation

/-!
# Tests for normal surfaces

* In a tetrahedron the normal discs are triangles and squares.
* The link of the vertex in a lens space is normal, a small sphere around the middle of the edge is
  not.
* Discs that cross only one edge, that wind along a face in the boundary, or that surround the end
  of an edge there, are not normal.
-/

namespace Published3.PolyhedralGluing.NormalSanity

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- The disc `δ` crosses the side `d`. -/
def Crosses (A : G.DiscSystem) (δ : A.Disc) (d : D) : Prop :=
  ∃ p : Crossing A.count, p.1 = d ∧ A.disc p = δ

/-- The two ends of an arc are on one disc. -/
private theorem disc_arc (A : G.DiscSystem) (p : Crossing A.count) : A.disc (A.arc p) = A.disc p :=
  (Quot.sound (Or.inl rfl) : A.disc p = A.disc (A.arc p)).symm

/-- A crossing with an edge is seen from both of its faces. -/
private theorem disc_reverse (A : G.DiscSystem) (p : Crossing A.count) :
    A.disc (p.reverse G.flip A.count_flip) = A.disc p :=
  (Quot.sound (Or.inr rfl) : A.disc p = A.disc _).symm

/-- An edge is crossed from both of its faces. -/
private theorem crosses_flip {A : G.DiscSystem} {δ : A.Disc} {d : D} (h : Crosses A δ d) :
    Crosses A δ (G.flip d) := by
  obtain ⟨p, rfl, rfl⟩ := h
  exact ⟨p.reverse G.flip A.count_flip, rfl, disc_reverse A p⟩

/-- A normal curve that crosses a side of a triangle crosses exactly one of the other sides. -/
private theorem crosses_iff {A : G.DiscSystem} (h : A.IsNormal) {δ : A.Disc} {d e f : D}
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hface : ∀ g ∈ ({d, e, f} : Set D), ∀ g', G.next.SameCycle g g' → g' = d ∨ g' = e ∨ g' = f)
    (hd : Crosses A δ d) : Crosses A δ e ↔ ¬ Crosses A δ f := by
  obtain ⟨p, rfl, hp⟩ := hd
  have uniq : ∀ q r : Crossing A.count, A.disc q = δ → A.disc r = δ → q.1 = r.1 → q = r :=
    fun q r hq hr e => h.eq_of_disc_eq q r e (hq.trans hr.symm)
  have ne : ∀ q, A.disc q = δ → (A.arc q).1 ≠ q.1 := fun q hq e =>
    A.arc_ne q (uniq _ _ ((disc_arc A q).trans hq) hq e)
  have hq := (disc_arc A p).trans hp
  have h₁ := (hface _ (by simp) _ (A.sameCycle_arc p)).resolve_left (ne p hp)
  constructor
  · rintro ⟨r, rfl, hr⟩ ⟨s, rfl, hs⟩
    have key : ∀ t u : Crossing A.count, A.disc u = δ → A.arc p = t → p.1 ≠ u.1 → t.1 ≠ u.1 →
        (A.arc u).1 ≠ p.1 ∧ (A.arc u).1 ≠ t.1 := by
      rintro _ u hu rfl h₁ h₂
      have hu' := (disc_arc A u).trans hu
      refine ⟨fun e => h₂ ?_, fun e => h₁ ?_⟩
      · rw [← uniq _ _ hu' hp e, A.arc_arc]
      · rw [← A.arc_arc p, ← uniq _ _ hu' hq e, A.arc_arc]
    rcases h₁ with h₁ | h₁
    · have := key r s hs (uniq _ _ hq hr h₁) hdf hef
      rcases hface _ (by simp) _ (A.sameCycle_arc s) with h₂ | h₂ | h₂
      exacts [this.1 h₂, this.2 h₂, ne s hs h₂]
    · have := key s r hr (uniq _ _ hq hs h₁) hde hef.symm
      rcases hface _ (by simp) _ (A.sameCycle_arc r) with h₂ | h₂ | h₂
      exacts [this.1 h₂, ne r hr h₂, this.2 h₂]
  · exact fun hf => ⟨_, h₁.resolve_right fun e => hf ⟨_, e, hq⟩, hq⟩

/-- A normal curve crosses a side of a triangle if and only if it crosses exactly one of the others.
-/
private theorem crosses_iff_of_triangles {A : G.DiscSystem} (h : A.IsNormal) (δ : A.Disc)
    (h₃ : G.next ^ 3 = 1) (hne : ∀ d, d ≠ G.next d ∧ d ≠ G.next (G.next d)) (d : D) :
    Crosses A δ d ↔ ¬ (Crosses A δ (G.next d) ↔ Crosses A δ (G.next (G.next d))) := by
  have h₃' : ∀ d, G.next (G.next (G.next d)) = d := fun d =>
    congrArg (fun f : Equiv.Perm _ => f d) h₃
  have hx : ∀ d, Crosses A δ d → (Crosses A δ (G.next d) ↔ ¬ Crosses A δ (G.next (G.next d))) := by
    refine fun d => crosses_iff h (hne d).1 (hne d).2 (hne _).1 ?_
    rintro g (rfl | rfl | rfl) g' hg
    · exact (SameCycle.sameCycle_iff_of_pow_three h₃).1 hg
    · exact (SameCycle.sameCycle_iff_of_pow_three h₃).1 (Equiv.Perm.sameCycle_apply_left.1 hg)
    · exact (SameCycle.sameCycle_iff_of_pow_three h₃).1
        (Equiv.Perm.sameCycle_apply_left.1 (Equiv.Perm.sameCycle_apply_left.1 hg))
  have h₀ := hx d
  have h₁ := hx (G.next d)
  have h₂ := hx (G.next (G.next d))
  rw [h₃'] at h₁ h₂
  tauto

/-- **Triangles and squares.** The boundary of a normal disc in a tetrahedron, some faces of which
may be glued, crosses exactly the edges that join a set of vertices to the other vertices. -/
theorem exists_vertices {G : PolyhedralGluing (⊤ : SimpleGraph (Fin 4)).Dart}
    (hn : G.next = tetrahedron.next) (hf : G.flip = tetrahedron.flip) {A : G.DiscSystem}
    (h : A.IsNormal) (δ : A.Disc) : ∃ S : Set (Fin 4), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ d, Crosses A δ d ↔ ¬ (d.fst ∈ S ↔ d.snd ∈ S) := by
  have hface := crosses_iff_of_triangles h δ (hn ▸ Equiv.ext (by decide +kernel))
    (hn ▸ by decide +kernel)
  -- the edge between two vertices is crossed
  let x (a b : Fin 4) : Prop := ∃ h : a ≠ b, Crosses A δ ⟨(a, b), h⟩
  have hs : ∀ a b, x a b → x b a := by
    rintro a b ⟨hab, h⟩
    refine ⟨hab.symm, ?_⟩
    have := crosses_flip h
    rw [hf] at this
    exact this
  have hs' : ∀ a b, x a b ↔ x b a := fun a b => ⟨hs a b, hs b a⟩
  have hx : ∀ {a b} (h : a ≠ b), x a b ↔ Crosses A δ ⟨(a, b), h⟩ := fun h =>
    ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩
  have key : ∀ a b c : Fin 4, ∀ (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
      tetrahedron.next ⟨(a, b), hab⟩ = ⟨(b, c), hbc⟩ ∧
          tetrahedron.next ⟨(b, c), hbc⟩ = ⟨(c, a), hca⟩ ∨
        tetrahedron.next ⟨(b, a), hab.symm⟩ = ⟨(a, c), hca.symm⟩ ∧
          tetrahedron.next ⟨(a, c), hca.symm⟩ = ⟨(c, b), hbc.symm⟩ := by
    decide +kernel
  have ht : ∀ a b c, a ≠ b → b ≠ c → c ≠ a → (x a b ↔ ¬ (x b c ↔ x c a)) := by
    intro a b c hab hbc hca
    rcases key a b c hab hbc hca with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have := hface ⟨(a, b), hab⟩
      rwa [hn, h₁, h₂, ← hx, ← hx, ← hx] at this
    · have := hface ⟨(b, a), hab.symm⟩
      rw [hn, h₁, h₂, ← hx, ← hx, ← hx] at this
      rw [hs' a b, this, hs' a c, hs' c b]
      exact not_congr Iff.comm
  have hS : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
      Crosses A δ d ↔ ¬ (¬ x 0 d.fst ↔ ¬ x 0 d.snd) := by
    rintro ⟨⟨a, b⟩, hab⟩
    change _ ↔ ¬ (¬ x 0 a ↔ ¬ x 0 b)
    rw [← hx hab]
    have h₀ : ¬ x 0 0 := fun h => h.1 rfl
    by_cases ha : a = 0
    · subst ha
      tauto
    · by_cases hb : b = 0
      · subst hb
        rw [hs' a 0]
        tauto
      · have := ht 0 a b (Ne.symm ha) hab hb
        rw [hs' b 0] at this
        tauto
  refine ⟨{b | ¬ x 0 b}, ⟨0, fun h => h.1 rfl⟩, ?_, hS⟩
  obtain ⟨p, rfl⟩ := Quot.exists_rep δ
  have hp := (hS p.1).1 ⟨p, rfl, rfl⟩
  by_cases h : x 0 p.1.fst
  · exact ⟨_, fun h' => h' h⟩
  · exact ⟨p.1.snd, fun h' => hp (iff_of_true h h')⟩

/-- The end of the edge near which a crossing of the vertex link of a lens space lies. -/
private def lensVertex {n : ℕ} (p : Crossing fun _ : ZMod n × Bool => 2) : ZMod n :=
  if p.2 = 0 ↔ p.1.2 = true then p.1.1 else p.1.1 + 1

/-- The two crossings with one side are near different ends of the edge. -/
private theorem lensVertex_injective {n : ℕ} [Fact (1 < n)] (d : ZMod n × Bool) (s t : Fin 2)
    (h : lensVertex ⟨d, s⟩ = lensVertex ⟨d, t⟩) : s = t := by
  obtain ⟨i, b⟩ := d
  revert s t
  cases b <;> simp [Fin.forall_fin_two, lensVertex]

/-- Example. The sphere around the vertex of a lens space, which consists of bigons, is normal if
the equator has more than one edge. -/
theorem isNormal_lens_iff {n : ℕ} [NeZero n] (k : ZMod n) :
    (lens n k).vertexLink.IsNormal ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hn
    obtain rfl : n = 1 := by have := NeZero.pos n; omega
    exact (lens 1 k).vertexLink.arc_ne ⟨(0, true), (1 : Fin 2)⟩
      (h.eq_of_disc_eq _ _ (Prod.ext (Subsingleton.elim _ _) rfl) (disc_arc _ _))
  intro hn
  have : Fact (1 < n) := ⟨hn⟩
  have h₂ : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  have hv : ∀ p q, (lens n k).vertexLink.disc p = (lens n k).vertexLink.disc q →
      lensVertex p = lensVertex q := by
    refine fun p q h => congrArg (Quot.lift lensVertex ?_) h
    rintro ⟨⟨i, b⟩, t⟩ _ (rfl | rfl) <;> obtain rfl | rfl := h₂ t
    · change _ = lensVertex ⟨(lens n k).next.symm (i, b), 1⟩
      cases b <;> simp [lensVertex, lens]
    · change _ = lensVertex ⟨(lens n k).next (i, b), 0⟩
      cases b <;> simp [lensVertex, lens]
    · change _ = lensVertex ⟨(i, !b), 1⟩
      cases b <;> simp [lensVertex]
    · change _ = lensVertex ⟨(i, !b), 0⟩
      cases b <;> simp [lensVertex]
  have hg : ∀ d, (lens n k).glue d ≠ d := fun d h => by
    have h : (!d.2) = d.2 := congrArg Prod.snd h
    simp at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨d, s⟩ ⟨_, t⟩ rfl h
    exact congrArg (Sigma.mk d) (lensVertex_injective d s t (hv _ _ h))
  · rintro ⟨⟨i, b⟩, s⟩ h
    have h : b = !b := by obtain rfl | rfl := h₂ s <;> exact congrArg Prod.snd h
    simp at h
  · exact fun _ _ _ h => absurd h (hg _)
  · exact fun _ _ h => absurd h (hg _)

/-- Example. The small sphere around the middle of the edge of a lens space crosses it twice. -/
theorem not_isNormal_lensSpheres : ¬ lensSpheres.IsNormal := fun h =>
  absurd (h.eq_of_disc_eq ⟨(0, true), (3 : Fin 8)⟩ _ (by decide) (disc_arc _ _).symm) (by decide)

/-- Example. The meridian disc of a solid torus is not normal in a cylinder whose ends are glued, if
there is only one vertical edge. -/
theorem not_isNormal_meridianDisc : ¬ meridianDisc.IsNormal := fun h =>
  h.arc_ne_flip ⟨3, (0 : Fin 1)⟩ rfl

/-- Example. A curve that runs twice through each of two faces in the boundary is not normal. -/
theorem not_isNormal_wave : ¬ wave.IsNormal := fun h => by
  let p : Crossing wave.count := ⟨(0, true), (0 : Fin 1)⟩
  let q := (wave.arc p).reverse _ wave.count_flip
  let r := (wave.arc q).reverse _ wave.count_flip
  have e : wave.disc r = wave.disc p :=
    (disc_reverse _ _).trans ((disc_arc _ _).trans ((disc_reverse _ _).trans (disc_arc _ _)))
  exact absurd (h.eq_or_eq_arc p r rfl ⟨2, by decide⟩ e.symm) (by decide)

/-- Example. The equator of a ball with three edges between two poles crosses every edge once. It is
not normal if two of the three faces are glued and one is in the boundary. -/
theorem not_isNormal_foldedDisc : ¬ foldedDisc.IsNormal := fun h =>
  (h.not_adjacent ⟨(1, true), (0 : Fin 1)⟩ (by decide) (by decide) (by decide)).1 rfl

/-- Example. A curve around an end of an edge at a truncated vertex is not normal. -/
theorem not_isNormal_truncate {d : D} (hd : G.glue d ≠ d) (hd' : G.glue (G.flip d) ≠ G.flip d) :
    ¬ G.truncate.vertexLink.IsNormal := fun h =>
  (h.not_adjacent ⟨(d, 0), (0 : Fin 2)⟩ (fun e => hd (congrArg Prod.fst e))
    (fun e => hd' (congrArg Prod.fst e)) rfl).2 rfl

end Published3.PolyhedralGluing.NormalSanity
