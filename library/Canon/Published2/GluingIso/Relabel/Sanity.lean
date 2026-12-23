/-
Tests for the relabelling of a gluing of tetrahedra.
-/
import Canon.Published2.GluingIso
import Canon.Published2.GluingIso.Relabel

/-!
# Tests for the relabelling of a gluing of tetrahedra

Relabelling is an action: the trivial relabelling changes nothing, and two relabellings compose.
The gluings that arise from a gluing are those isomorphic to it in the sense of the library.
-/

namespace Published2.GluingIso.RelabelSanity

universe u v w

variable {τ : Type u} {τ' : Type v} {τ'' : Type w} (g : TetrahedralGluing τ) (e : τ ≃ τ')
  (π : τ → Equiv.Perm (Fin 4))

private theorem gluing_ext {g h : TetrahedralGluing τ} (h1 : ∀ f, g.partner f = h.partner f)
    (h2 : ∀ f, g.vertexMap f = h.vertexMap f) : g = h := by
  obtain ⟨_, _⟩ := g
  obtain ⟨_, _⟩ := h
  obtain rfl := funext h1
  obtain rfl := funext h2
  rfl

/-- Property. The faces of the new gluing are paired as they were before. -/
theorem relabel_partner (t : τ) (a : Fin 4) :
    (relabel g e π).partner (e t, π t a) =
      (e (g.partner (t, a)).1, π (g.partner (t, a)).1 (g.partner (t, a)).2) := by
  change e.prodShear π (g.partner ((e.prodShear π).symm (e.prodShear π (t, a)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Property. The vertex maps of the new gluing carry the new names of the vertices to each other.
-/
theorem relabel_vertexMap (t : τ) (a b : Fin 4) :
    (relabel g e π).vertexMap (e t, π t a) (π t b) =
      π (g.partner (t, a)).1 (g.vertexMap (t, a) b) := by
  change (π (g.partner ((e.prodShear π).symm (e.prodShear π (t, a)))).1 *
    g.vertexMap ((e.prodShear π).symm (e.prodShear π (t, a))) *
      (π ((e.prodShear π).symm (e.prodShear π (t, a))).1)⁻¹) (π t b) = _
  rw [Equiv.symm_apply_apply]
  change π _ (g.vertexMap (t, a) ((π t).symm (π t b))) = _
  rw [Equiv.symm_apply_apply]

/-- Example. The trivial relabelling changes nothing. -/
theorem relabel_refl : relabel g (Equiv.refl τ) 1 = g := by
  refine gluing_ext (fun f => relabel_partner g (Equiv.refl τ) 1 f.1 f.2) fun f => ?_
  exact Equiv.ext fun b => relabel_vertexMap g (Equiv.refl τ) 1 f.1 f.2 b

/-- Example. Exchanging two vertices of a tetrahedron whose faces are glued in the pairs `0 1` and
`2 3` gives another gluing. -/
theorem exists_relabel_ne : ∃ (K : TetrahedralGluing Unit) (π : Unit → Equiv.Perm (Fin 4)),
    relabel K (Equiv.refl Unit) π ≠ K := by
  let ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hρ : ρ⁻¹ = ρ ∧ (∀ a, ρ (ρ a) = a) ∧ ∀ a, ρ a ≠ a := by decide
  refine ⟨⟨fun f => ((), ρ f.2), fun _ => ρ, fun f => Prod.ext rfl (hρ.2.1 f.2),
    fun f h => hρ.2.2 f.2 (congrArg Prod.snd h), fun _ => rfl, fun _ => hρ.1.symm⟩,
    fun _ => Equiv.swap 1 2, fun h => ?_⟩
  have h1 := relabel_partner ⟨fun f => ((), ρ f.2), fun _ => ρ, fun f => Prod.ext rfl (hρ.2.1 f.2),
    fun f h => hρ.2.2 f.2 (congrArg Prod.snd h), fun _ => rfl, fun _ => hρ.1.symm⟩ (Equiv.refl Unit)
    (fun _ => Equiv.swap 1 2) () 0
  rw [h] at h1
  have h2 : ρ (Equiv.swap 1 2 0) ≠ Equiv.swap 1 2 (ρ 0) := by decide
  exact h2 (congrArg Prod.snd h1)

/-- Property. Two relabellings compose. -/
theorem relabel_relabel (e' : τ' ≃ τ'') (π' : τ' → Equiv.Perm (Fin 4)) :
    relabel (relabel g e π) e' π' = relabel g (e.trans e') fun t => π' (e t) * π t := by
  refine gluing_ext (fun f => ?_) fun f => Equiv.ext fun b => ?_ <;>
    obtain ⟨⟨t, a⟩, rfl⟩ := ((e.trans e').prodShear fun t => π' (e t) * π t).surjective f
  · refine (relabel_partner (relabel g e π) e' π' (e t) (π t a)).trans ?_
    rw [relabel_partner]
    exact (relabel_partner g (e.trans e') (fun t => π' (e t) * π t) t a).symm
  · obtain ⟨b, rfl⟩ := (π' (e t) * π t).surjective b
    refine (relabel_vertexMap (relabel g e π) e' π' (e t) (π t a) (π t b)).trans ?_
    rw [relabel_partner, relabel_vertexMap]
    exact (relabel_vertexMap g (e.trans e') (fun t => π' (e t) * π t) t a b).symm

/-- Link. The gluings that arise by relabelling are the isomorphic ones. -/
theorem isIso_iff (L : TetrahedralGluing τ') : g.IsIso L ↔ ∃ e π, relabel g e π = L := by
  refine exists_congr fun e => exists_congr fun π => ⟨fun h => ?_, ?_⟩
  · refine gluing_ext (fun f => ?_) fun f => Equiv.ext fun b => ?_ <;>
      obtain ⟨⟨t, a⟩, rfl⟩ := (e.prodShear π).surjective f
    · exact (relabel_partner g e π t a).trans (h (t, a)).1.symm
    · obtain ⟨b, rfl⟩ := (π t).surjective b
      refine (relabel_vertexMap g e π t a b).trans ?_
      change _ = L.vertexMap (e t, π t a) (π t b)
      rw [(h (t, a)).2]
      exact (congrArg (fun x => π _ (g.vertexMap (t, a) x)) ((π t).symm_apply_apply b)).symm
  · rintro rfl ⟨t, a⟩
    refine ⟨relabel_partner g e π t a, Equiv.ext fun b => ?_⟩
    obtain ⟨b, rfl⟩ := (π t).surjective b
    refine (relabel_vertexMap g e π t a b).trans ?_
    exact (congrArg (fun x => π _ (g.vertexMap (t, a) x)) ((π t).symm_apply_apply b)).symm

end Published2.GluingIso.RelabelSanity
