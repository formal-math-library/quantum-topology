import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.SimplePattern
import Canon.Published3.PolyhedralGluing.Isomorphism

/-!
# Tests for isomorphisms of gluings of polyhedra

* They can be composed and inverted, and they carry the boundary to the boundary.
* The darts of a gluing can be renamed, and the new gluing is determined by the new names.
* Two lens spaces `L(n, k)` are isomorphic only for the same `k`, as orientations are preserved.
-/

namespace Published3.PatternedGluing.IsomorphismSanity

open PolyhedralGluing

variable {D D' D'' : Type*} [Finite D] [Finite D'] [Finite D''] {P : PatternedGluing D}
  {P' : PatternedGluing D'} {P'' : PatternedGluing D''}

/-- The identity is an isomorphism. -/
theorem refl (P : PatternedGluing D) : P.IsIsomorphism P (Equiv.refl D) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- The inverse of an isomorphism. -/
theorem symm {e : D ≃ D'} (h : P.IsIsomorphism P' e) : P'.IsIsomorphism P e.symm := by
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩ <;>
    obtain ⟨d, rfl⟩ := e.surjective d
  · simp [h.next]
  · simp [h.flip]
  · simp [h.glue]
  · simp [h.mem_pattern_iff]
  · simp [h.mem_patternVertices_iff]

/-- The composite of two isomorphisms. -/
theorem trans {e : D ≃ D'} {e' : D' ≃ D''} (h : P.IsIsomorphism P' e)
    (h' : P'.IsIsomorphism P'' e') : P.IsIsomorphism P'' (e.trans e') :=
  ⟨fun d => by simp [h'.next, h.next], fun d => by simp [h'.flip, h.flip],
    fun d => by simp [h'.glue, h.glue],
    fun d => (h'.mem_pattern_iff _).trans (h.mem_pattern_iff d),
    fun d => (h'.mem_patternVertices_iff _).trans (h.mem_patternVertices_iff d)⟩

/-- Edges in the boundary are carried to edges in the boundary. -/
private theorem isBoundaryEdge_apply {G : PolyhedralGluing D} {G' : PolyhedralGluing D'}
    {e : D ≃ D'} (hf : ∀ d, G'.flip (e d) = e (G.flip d)) (hg : ∀ d, G'.glue (e d) = e (G.glue d))
    {d : D}
    (hd : G.IsBoundaryEdge d) : G'.IsBoundaryEdge (e d) := by
  obtain ⟨s, hs, hd⟩ := hd
  have key : ∃ t ∈ Subgroup.closure {G'.flip, G'.glue}, ∀ d, t (e d) = e (s d) := by
    clear hd
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain rfl | rfl := hs
      · exact ⟨_, Subgroup.subset_closure (Or.inl rfl), hf⟩
      · exact ⟨_, Subgroup.subset_closure (Or.inr rfl), hg⟩
    | one => exact ⟨1, one_mem _, fun _ => rfl⟩
    | mul s s' _ _ hs hs' =>
      obtain ⟨t, ht, hs⟩ := hs
      obtain ⟨t', ht', hs'⟩ := hs'
      exact ⟨t * t', mul_mem ht ht', fun d => by simp [hs', hs]⟩
    | inv s _ hs =>
      obtain ⟨t, ht, hs⟩ := hs
      exact ⟨t⁻¹, inv_mem ht, fun d => by rw [Equiv.Perm.inv_eq_iff_eq, hs]; simp⟩
  obtain ⟨t, ht, key⟩ := key
  exact ⟨t, ht, by rw [key, hg, hd]⟩

/-- An edge lies in the boundary if and only if the corresponding edge does. -/
theorem isBoundaryEdge_iff {e : D ≃ D'} (h : P.IsIsomorphism P' e) (d : D) :
    P'.IsBoundaryEdge (e d) ↔ P.IsBoundaryEdge d :=
  ⟨fun hd => by simpa using isBoundaryEdge_apply (symm h).flip (symm h).glue hd,
    isBoundaryEdge_apply h.flip h.glue⟩

/-- A gluing of polyhedra with renamed darts. -/
private def rename (G : PolyhedralGluing D) (e : D ≃ D') : PolyhedralGluing D' where
  next := e.permCongr G.next
  flip := e.permCongr G.flip
  glue := e.permCongr G.glue
  flip_flip d := by simp [G.flip_flip]
  flip_ne d h := G.flip_ne (e.symm d) (e.injective (by simpa using h))
  glue_glue d := by simp [G.glue_glue]
  next_glue_next d h := by
    have h : G.glue (e.symm d) ≠ e.symm d := fun h' => h (by simp [h'])
    simp [G.next_glue_next _ h]
  not_sameCycle_glue d h := by
    have h : G.glue (e.symm d) ≠ e.symm d := fun h' => h (by simp [h'])
    rintro ⟨m, hm⟩
    rw [← Equiv.permCongrHom_coe, ← map_zpow] at hm
    exact G.not_sameCycle_glue _ h ⟨m, e.injective (by simpa using hm)⟩

/-- The darts can be renamed in every way, and the new gluing is determined by the names. -/
theorem existsUnique_isIsomorphism (P : PatternedGluing D) (e : D ≃ D') :
    ∃! P' : PatternedGluing D', P.IsIsomorphism P' e := by
  have hn : ∀ d, (rename P.toPolyhedralGluing e).next (e d) = e (P.next d) := by simp [rename]
  have hf : ∀ d, (rename P.toPolyhedralGluing e).flip (e d) = e (P.flip d) := by simp [rename]
  have hg : ∀ d, (rename P.toPolyhedralGluing e).glue (e d) = e (P.glue d) := by simp [rename]
  refine ⟨{
    toPolyhedralGluing := rename P.toPolyhedralGluing e
    pattern := e '' P.pattern
    patternVertices := {v | ∃ d, P.vertexOf d ∈ P.patternVertices ∧ vertexOf _ (e d) = v}
    flip_mem_pattern := ?_
    glue_mem_pattern := ?_
    isBoundaryEdge := ?_
    vertexOf_mem := ?_
    exists_glue_eq := ?_ }, ⟨hn, hf, hg, by simp, fun d => ⟨?_, fun h => ⟨d, h, rfl⟩⟩⟩, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, P.flip_mem_pattern hd, (hf d).symm⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, P.glue_mem_pattern hd, (hg d).symm⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact isBoundaryEdge_apply hf hg (P.isBoundaryEdge hd)
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨d, P.vertexOf_mem hd, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨d', h, h'⟩ := P.exists_glue_eq hd
    exact ⟨e d', (hg d').trans (congrArg e h), (vertexOf_apply_eq_iff hn hf hg).2 h'⟩
  · rintro ⟨d', hd', h⟩
    exact (vertexOf_apply_eq_iff hn hf hg).1 h ▸ hd'
  · rintro ⟨⟨n, f, g, _, _, _, _, _⟩, b, V, _, _, _, _, _⟩ h
    have hn' : n = e.permCongr P.next := by
      ext d
      obtain ⟨d, rfl⟩ := e.surjective d
      simpa using h.next d
    have hf' : f = e.permCongr P.flip := by
      ext d
      obtain ⟨d, rfl⟩ := e.surjective d
      simpa using h.flip d
    have hg' : g = e.permCongr P.glue := by
      ext d
      obtain ⟨d, rfl⟩ := e.surjective d
      simpa using h.glue d
    have hb : b = e '' P.pattern := by
      ext d
      obtain ⟨d, rfl⟩ := e.surjective d
      simpa using h.mem_pattern_iff d
    subst hn' hf' hg' hb
    have hV : V = {v | ∃ d, P.vertexOf d ∈ P.patternVertices ∧
        vertexOf (rename P.toPolyhedralGluing e) (e d) = v} := by
      ext v
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
      obtain ⟨d, rfl⟩ := e.surjective d
      refine (h.mem_patternVertices_iff d).trans ⟨fun h => ⟨d, h, rfl⟩, fun ⟨d', hd', h⟩ => ?_⟩
      exact (vertexOf_apply_eq_iff hn hf hg).1 h ▸ hd'
    subst hV
    rfl

/-- The side `m` steps further in a face of a lens space. -/
private theorem lens_next_pow {n : ℕ} [NeZero n] (k : ZMod n) (m : ℕ) (d : ZMod n × Bool) :
    ((lens n k).next ^ m) d = (cond d.2 (d.1 + m) (d.1 - m), d.2) := by
  induction m with
  | zero => obtain ⟨i, _ | _⟩ := d <;> simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    obtain ⟨i, _ | _⟩ := d <;> simp [lens] <;> ring

/-- **Lens spaces.** The gluing of a ball to `L(n, k)` is isomorphic to that for `L(n, l)` only if
`k = l`. -/
theorem exists_lens_iff (n : ℕ) [NeZero n] (k l : ZMod n) :
    (∃ e, (ofGluing (lens n k)).IsIsomorphism (ofGluing (lens n l)) e) ↔ k = l := by
  constructor
  · rintro ⟨e, h⟩
    have hk : ∀ (k : ZMod n) d,
        (lens n k).flip ((lens n k).glue d) = ((lens n k).next ^ k.val) d := by
      rintro k ⟨i, _ | _⟩ <;> rw [lens_next_pow] <;> simp [lens]
    have hp : ∀ (m : ℕ) d, ((lens n l).next ^ m) (e d) = e (((lens n k).next ^ m) d) := by
      intro m d
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        exact h.next _
    have e₁ := hp k.val (0, true)
    rw [← hk] at e₁
    have e₂ : (lens n l).flip ((lens n l).glue (e (0, true))) = _ :=
      (congrArg _ (h.glue _)).trans (h.flip _)
    rw [hk] at e₂
    have e₃ := e₁.trans e₂.symm
    rw [lens_next_pow, lens_next_pow] at e₃
    generalize e (0, true) = x at e₃
    obtain ⟨i, _ | _⟩ := x <;> simpa using e₃
  · rintro rfl
    exact ⟨_, refl _⟩

end Published3.PatternedGluing.IsomorphismSanity
