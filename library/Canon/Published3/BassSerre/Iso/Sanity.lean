/-
Tests for isomorphisms of graphs of groups.
-/
import Canon.Lemmas.Links3.BassSerre.IsoRealisation
import Canon.Published3.BassSerre.Iso

/-!
# Tests for isomorphisms of graphs of groups

* `ends`: the isomorphism of the graphs keeps the ends of the edges.
* `nonempty_mulEquiv`: isomorphic graphs of groups have isomorphic fundamental groups.
* `nonempty_realisation`: they are the quotients of the same actions.
* `isEmpty_iso`: the loops with the group `ℤ` and the homomorphisms `1, 1` and `1, 2` are not
  isomorphic.
* `refl`, `nonempty_iso_twist`, `nonempty_iso_reverse`: the identity, the change of a homomorphism
  by conjugations, and the other orientation.
-/

namespace Published3.BassSerre.IsoSanity

universe u

variable {Γ Γ' : BassSerre.GraphOfGroups.{u}}

/-- The isomorphism of the graphs keeps the ends of the edges. -/
theorem ends (φ : Iso Γ Γ') (e : Γ.E) : s(φ.vertex (Γ.tail e), φ.vertex (Γ.head e)) =
    s(Γ'.tail (φ.edge e), Γ'.head (φ.edge e)) := by
  have h1 := φ.source_dart (e, true)
  have h2 := φ.source_dart (e, false)
  rw [Iso.dart] at h1 h2
  cases h : φ.isOriented e <;> rw [h] at h1 h2
  · exact Sym2.eq_iff.2 (.inr ⟨h1.symm, h2.symm⟩)
  · exact Sym2.eq_iff.2 (.inl ⟨h1.symm, h2.symm⟩)

/-- Isomorphic graphs of groups have isomorphic fundamental groups. -/
theorem nonempty_mulEquiv (φ : Iso Γ Γ') {T : Set Γ.E} {T' : Set Γ'.E}
    (hT : IsMaximalTree Γ.tail Γ.head T) (hT' : IsMaximalTree Γ'.tail Γ'.head T') :
    Nonempty (FundamentalGroup Γ T ≃* FundamentalGroup Γ' T') :=
  φ.nonempty_mulEquiv hT hT'

/-- Isomorphic graphs of groups are the quotients of the same actions. -/
theorem nonempty_realisation (φ : Iso Γ Γ') {T : Set Γ'.E} {G V : Type*} [Group G] [MulAction G V]
    {X : SimpleGraph V} (R : Realisation Γ' T G X) : Nonempty (Realisation Γ ∅ G X) :=
  ⟨φ.pullback R⟩

/-- The identity of a graph of groups. -/
def refl (Γ : BassSerre.GraphOfGroups.{u}) : Iso Γ Γ where
  vertex := .refl _
  edge := .refl _
  isOriented _ := true
  vertexIso _ := .refl _
  edgeIso _ := .refl _
  δ _ := 1
  map_edgeHom d c := by
    obtain ⟨e, _ | _⟩ := d
    · exact congrArg (Sigma.mk (Γ.head e)) (by rw [one_mul, inv_one, mul_one]; rfl)
    · exact congrArg (Sigma.mk (Γ.tail e)) (by rw [one_mul, inv_one, mul_one]; rfl)

/-- The graph of groups where the homomorphisms to the groups of the heads are changed by
conjugations. -/
abbrev twist (Γ : BassSerre.GraphOfGroups.{u}) (a : ∀ e, Γ.vertexGroup (Γ.head e)) :
    BassSerre.GraphOfGroups.{u} :=
  { Γ with
    ω := fun e => (MulAut.conj (a e)).toMonoidHom.comp (Γ.ω e)
    ω_injective := fun e => (MulAut.conj (a e)).injective.comp (Γ.ω_injective e) }

/-- A change of the homomorphisms by conjugations gives an isomorphic graph of groups. -/
theorem nonempty_iso_twist (Γ : BassSerre.GraphOfGroups.{u})
    (a : ∀ e, Γ.vertexGroup (Γ.head e)) : Nonempty (Iso Γ (twist Γ a)) :=
  ⟨{ vertex := .refl _
     edge := .refl _
     isOriented := fun _ => true
     vertexIso := fun _ => .refl _
     edgeIso := fun _ => .refl _
     δ := fun | (e, true) => (1 : Γ.vertexGroup (Γ.tail e)) | (e, false) => (a e)⁻¹
     map_edgeHom := fun d c => by
      obtain ⟨e, _ | _⟩ := d
      · refine congrArg (Sigma.mk (Γ.head e)) ?_
        show Γ.ω e c = (a e)⁻¹ * (a e * Γ.ω e c * (a e)⁻¹) * (a e)⁻¹⁻¹
        simp [mul_assoc]
      · refine congrArg (Sigma.mk (Γ.tail e)) ?_
        show Γ.α e c = 1 * Γ.α e c * 1⁻¹
        simp }⟩

/-- The graph of groups with the other orientation of the edges. -/
abbrev reverse (Γ : BassSerre.GraphOfGroups.{u}) : BassSerre.GraphOfGroups.{u} :=
  { Γ with
    tail := Γ.head
    head := Γ.tail
    connected := fun x y => Relation.ReflTransGen.mono (fun _ _ ⟨e, h⟩ => ⟨e, h.symm.imp
      (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩) _ _ (Γ.connected x y)
    α := Γ.ω
    ω := Γ.α
    α_injective := Γ.ω_injective
    ω_injective := Γ.α_injective }

/-- The other orientation of the edges gives an isomorphic graph of groups. -/
theorem nonempty_iso_reverse (Γ : BassSerre.GraphOfGroups.{u}) : Nonempty (Iso Γ (reverse Γ)) :=
  ⟨{ vertex := .refl _
     edge := .refl _
     isOriented := fun _ => false
     vertexIso := fun _ => .refl _
     edgeIso := fun _ => .refl _
     δ := fun _ => 1
     map_edgeHom := fun d c => by
      obtain ⟨e, _ | _⟩ := d
      · exact congrArg (Sigma.mk (Γ.head e)) (by rw [one_mul, inv_one, mul_one]; rfl)
      · exact congrArg (Sigma.mk (Γ.tail e)) (by rw [one_mul, inv_one, mul_one]; rfl) }⟩

/-- One vertex and one loop with the group `ℤ` and the homomorphisms `n ↦ n` and `n ↦ k n`. -/
abbrev intLoop (k : ℕ) (hk : k ≠ 0) : BassSerre.GraphOfGroups.{0} where
  V := Unit
  E := Unit
  tail _ := ()
  head _ := ()
  nonempty := ⟨()⟩
  connected _ _ := .refl
  vertexGroup _ := Multiplicative ℤ
  edgeGroup _ := Multiplicative ℤ
  α _ := MonoidHom.id _
  ω _ := powMonoidHom k
  α_injective _ := Function.injective_id
  ω_injective _ := pow_left_injective hk

/-- The loops with the group `ℤ` and the homomorphisms `1, 1` and `1, 2` are not isomorphic. -/
theorem isEmpty_iso : IsEmpty (Iso (intLoop 1 one_ne_zero) (intLoop 2 two_ne_zero)) := by
  refine ⟨fun φ => ?_⟩
  let a : Multiplicative ℤ := .ofAdd 1
  obtain ⟨c, hc⟩ := (φ.vertexIso ()).surjective a
  have h1 : ∀ o, edgeHom (Γ := intLoop 1 one_ne_zero) ((), !o) c = c := by
    rintro (_ | _)
    exacts [rfl, pow_one _]
  have h2 : ∀ (o : Bool) (x : Multiplicative ℤ),
      edgeHom (Γ := intLoop 2 two_ne_zero) (φ.edge (), (!o) == o) x = x ^ 2 := by
    rintro (_ | _) x <;> rfl
  have h3 : φ.vertexIso () (edgeHom (Γ := intLoop 1 one_ne_zero) ((), !φ.isOriented ()) c) = _ :=
    congrArg (fun x : Σ _ : Unit, Multiplicative ℤ => x.2)
      (φ.map_edgeHom ((), !φ.isOriented ()) c)
  rw [h1, hc] at h3
  have h4 : ∀ d b : Multiplicative ℤ, a = d * b * d⁻¹ → a = b := fun d b h => by
    rwa [mul_inv_cancel_comm] at h
  have h5 : ∀ y : Multiplicative ℤ, a ≠ y ^ 2 := fun y hy => by
    have : (1 : ℤ) = y.toAdd + y.toAdd := (congrArg Multiplicative.toAdd hy).trans (two_nsmul _)
    omega
  exact h5 _ ((h4 _ _ h3).trans (h2 _ _))

end Published3.BassSerre.IsoSanity
