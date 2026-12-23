import Canon.Published3.CharacterVariety.DehnTwist
import Mathlib.Tactic.Group

/-!
# Tests for the Dehn twists on the representations of a surface group

The twist about `aᵢ` changes the value at `bᵢ` only, by the holonomy along the curve, and it is the
composition with an automorphism of the fundamental group. It is trivial exactly when the holonomy
is. In other standard generators of the same surface the definition gives the inverse of this twist,
the twist about `bᵢ` and, in genus two, the twist about a curve that runs through both handles.
-/

namespace Published3.DehnTwistRepresentation.Sanity

open scoped commutatorElement

universe u v

variable {g : ℕ} {π : Type u} {G : Type v} [Group π] [Group G]

/-- The homomorphism of a tuple has the entries of the tuple as its values. -/
private theorem equiv_apply (x) (i : Fin g) :
    surfaceRepresentationEquiv g G x (.of (.inl i)) = (x.1 i).1 ∧
      surfaceRepresentationEquiv g G x (.of (.inr i)) = (x.1 i).2 := by
  simp only [surfaceRepresentationEquiv, Equiv.coe_fn_mk, PresentedGroup.toGroup.of, Sum.elim_inl,
    Sum.elim_inr, and_self]

/-- Two homomorphisms are equal when they agree on the standard generators. -/
private theorem hom_ext (ψ : SurfaceGroup g ≃* π) {ρ σ : π →* G}
    (h : ∀ j, ρ (ψ (.of (.inl j))) = σ (ψ (.of (.inl j))) ∧
      ρ (ψ (.of (.inr j))) = σ (ψ (.of (.inr j)))) : ρ = σ :=
  MonoidHom.cancel_right (f := ψ.toMonoidHom) ψ.surjective |>.1 <| PresentedGroup.ext fun
    | .inl j => (h j).1
    | .inr j => (h j).2

/-- Value. The twist about `aᵢ` multiplies the value at `bᵢ` on the right by the inverse of the
value at `aᵢ` and does not change the values at the other generators. -/
theorem apply_generators (ψ : SurfaceGroup g ≃* π) (i j : Fin g) (ρ : π →* G) :
    dehnTwistRepresentation ψ i ρ (ψ (.of (.inl j))) = ρ (ψ (.of (.inl j))) ∧
      dehnTwistRepresentation ψ i ρ (ψ (.of (.inr j))) =
        if j = i then ρ (ψ (.of (.inr i))) * (ρ (ψ (.of (.inl i))))⁻¹
        else ρ (ψ (.of (.inr j))) := by
  simp only [dehnTwistRepresentation, MonoidHom.comp_apply, MonoidHom.coe_coe,
    MulEquiv.symm_apply_apply, equiv_apply]
  obtain rfl | hj := eq_or_ne j i
  · rw [Function.update_self, if_pos rfl]; exact ⟨rfl, rfl⟩
  · rw [Function.update_of_ne hj, if_neg hj]; exact ⟨rfl, rfl⟩

/-- Degenerate case. The twist about a curve does not change a homomorphism exactly when the
holonomy along the curve is trivial. -/
theorem eq_self_iff (ψ : SurfaceGroup g ≃* π) (i : Fin g) (ρ : π →* G) :
    dehnTwistRepresentation ψ i ρ = ρ ↔ ρ (ψ (.of (.inl i))) = 1 := by
  constructor
  · intro h
    have h1 := (apply_generators ψ i i ρ).2
    rwa [h, if_pos rfl, left_eq_mul, inv_eq_one] at h1
  · refine fun h => hom_ext ψ fun j => ⟨(apply_generators ψ i j ρ).1, ?_⟩
    rw [(apply_generators ψ i j ρ).2, h, inv_one, mul_one]
    split_ifs with hj
    · rw [hj]
    · rfl

/-- The surface with the other orientation: an automorphism of the surface group which puts the
handles in the other order and inverts their commutators. -/
private theorem exists_rev (y : Fin g → SurfaceGroup g × SurfaceGroup g)
    (hy : ∀ j, ⁅(y j).1, (y j).2⁆ =
      ⁅(.of (.inl j.rev) : SurfaceGroup g), (.of (.inr j.rev) : SurfaceGroup g)⁆⁻¹)
    (h : ∀ f : SurfaceGroup g →* SurfaceGroup g,
      (∀ j, f (.of (.inl j)) = (y j).1 ∧ f (.of (.inr j)) = (y j).2) →
        ∀ j, f (y j).1 = .of (.inl j) ∧ f (y j).2 = .of (.inr j)) :
    ∃ m : SurfaceGroup g ≃* SurfaceGroup g,
      ∀ j, m (.of (.inl j)) = (y j).1 ∧ m (.of (.inr j)) = (y j).2 := by
  have hy1 : (List.ofFn fun j => ⁅(y j).1, (y j).2⁆).prod = 1 := by
    rw [← inv_one, ← ((surfaceRepresentationEquiv g _).symm (.id _)).2, List.prod_inv_reverse]
    refine congrArg _ (List.ext_getElem (by simp) fun i _ _ => ?_)
    simp [hy, Fin.rev, Nat.sub_sub, add_comm]
    rfl
  let f := surfaceRepresentationEquiv g _ ⟨y, hy1⟩
  have hf := equiv_apply ⟨y, hy1⟩
  have h2 : f.comp f = .id _ := PresentedGroup.ext fun
    | .inl j => by rw [MonoidHom.comp_apply, (hf j).1]; exact (h f hf j).1
    | .inr j => by rw [MonoidHom.comp_apply, (hf j).2]; exact (h f hf j).2
  exact ⟨f.toMulEquiv f h2 h2, hf⟩

/-- In standard generators of the surface with the other orientation the twist about the curve `aᵢ`
multiplies the value at `bᵢ` by the value at `aᵢ`. -/
private theorem exists_mirror (ψ : SurfaceGroup g ≃* π) (i : Fin g) :
    ∃ φ : SurfaceGroup g ≃* π, φ (.of (.inl i.rev)) = (ψ (.of (.inl i)))⁻¹ ∧
      ∀ {G : Type v} [Group G] (ρ : π →* G) (j : Fin g),
        dehnTwistRepresentation φ i.rev ρ (ψ (.of (.inl j))) = ρ (ψ (.of (.inl j))) ∧
          dehnTwistRepresentation φ i.rev ρ (ψ (.of (.inr j))) =
            if j = i then ρ (ψ (.of (.inr i))) * ρ (ψ (.of (.inl i)))
            else ρ (ψ (.of (.inr j))) := by
  obtain ⟨m, hm⟩ := exists_rev (g := g) (fun j => ((.of (.inl j.rev))⁻¹,
    .of (.inl j.rev) * .of (.inr j.rev) * (.of (.inl j.rev))⁻¹))
    (fun j => by simp only [commutatorElement_def]; group) fun f hf j => by
      constructor <;> simp [hf, mul_assoc]
  refine ⟨m.trans ψ, by simp [hm], fun {G} _ ρ j => ?_⟩
  have h := apply_generators (m.trans ψ) i.rev j.rev ρ
  simp only [MulEquiv.trans_apply, hm, Fin.rev_rev, map_inv, inv_inj, map_mul, Fin.rev_inj] at h
  refine ⟨h.1, ?_⟩
  rw [h.1, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at h
  rw [h.2]
  split_ifs with hj
  · subst hj; group
  · group

/-- Property. In standard generators of the surface with the other orientation the twist about the
same curve is the inverse twist. -/
theorem exists_inverse (ψ : SurfaceGroup g ≃* π) (i : Fin g) :
    ∃ (φ : SurfaceGroup g ≃* π) (k : Fin g), φ (.of (.inl k)) = (ψ (.of (.inl i)))⁻¹ ∧
      ∀ {G : Type v} [Group G] (ρ : π →* G),
        dehnTwistRepresentation φ k (dehnTwistRepresentation ψ i ρ) = ρ ∧
          dehnTwistRepresentation ψ i (dehnTwistRepresentation φ k ρ) = ρ := by
  obtain ⟨φ, h1, h2⟩ := exists_mirror.{u, v} ψ i
  refine ⟨φ, _, h1, fun {G} _ ρ => ⟨hom_ext ψ fun j => ?_, hom_ext ψ fun j => ?_⟩⟩
  · simp only [h2, apply_generators]
    aesop
  · simp only [h2, apply_generators]
    aesop

/-- Property. The twist is compatible with the homomorphisms of `G`, in particular with
conjugation. -/
theorem comp_eq {H : Type*} [Group H] (f : G →* H) (ψ : SurfaceGroup g ≃* π) (i : Fin g)
    (ρ : π →* G) :
    dehnTwistRepresentation ψ i (f.comp ρ) = f.comp (dehnTwistRepresentation ψ i ρ) :=
  hom_ext ψ fun j => by
    simp only [apply_generators, MonoidHom.comp_apply, apply_ite f, map_mul, map_inv, and_self]

/-- Property. The twist acts through the fundamental group: it is the composition with an
automorphism of `π` that does not depend on the representation. -/
theorem exists_automorphism (ψ : SurfaceGroup g ≃* π) (i : Fin g) :
    ∃ τ : π ≃* π, ∀ {G : Type v} [Group G] (ρ : π →* G),
      dehnTwistRepresentation ψ i ρ = ρ.comp τ := by
  obtain ⟨φ, k, -, h⟩ := exists_inverse.{u, u} ψ i
  refine ⟨(dehnTwistRepresentation ψ i (.id π)).toMulEquiv (dehnTwistRepresentation φ k (.id π))
    ?_ ?_, fun {G} _ ρ => ?_⟩
  · rw [← comp_eq, MonoidHom.comp_id, (h _).2]
  · rw [← comp_eq, MonoidHom.comp_id, (h _).1]
  · exact comp_eq ρ ψ i (.id π)

/-- Example. The twist about the curve `bᵢ`, in standard generators that contain it: it multiplies
the value at `aᵢ` by the inverse of the value at `bᵢ`. -/
theorem exists_twist_b (ψ : SurfaceGroup g ≃* π) (i : Fin g) :
    ∃ (φ : SurfaceGroup g ≃* π) (k : Fin g), φ (.of (.inl k)) = ψ (.of (.inr i)) ∧
      ∀ {G : Type v} [Group G] (ρ : π →* G) (j : Fin g),
        dehnTwistRepresentation φ k ρ (ψ (.of (.inr j))) = ρ (ψ (.of (.inr j))) ∧
          dehnTwistRepresentation φ k ρ (ψ (.of (.inl j))) =
            if j = i then ρ (ψ (.of (.inl i))) * (ρ (ψ (.of (.inr i))))⁻¹
            else ρ (ψ (.of (.inl j))) := by
  obtain ⟨m, hm⟩ := exists_rev (g := g) (fun j => (.of (.inr j.rev), .of (.inl j.rev)))
    (fun j => by rw [commutatorElement_inv]) fun f hf j => by simp [hf]
  refine ⟨m.trans ψ, i.rev, by simp [hm], fun {G} _ ρ j => ?_⟩
  have h := apply_generators (m.trans ψ) i.rev j.rev ρ
  simpa only [MulEquiv.trans_apply, hm, Fin.rev_rev, Fin.rev_inj] using h

/-- Elements `x i`, `y i` of a group for which `⁅x 0, y 0⁆ * ⁅x 1, y 1⁆` is conjugate to `1` are the
values of a homomorphism from the surface group of genus two. -/
private theorem exists_hom_two (x y : Fin 2 → G) {r : G} (hr : r = 1) (z : G)
    (h : ⁅x 0, y 0⁆ * ⁅x 1, y 1⁆ = z * r * z⁻¹) :
    ∃ f : SurfaceGroup 2 →* G, ∀ i, f (.of (.inl i)) = x i ∧ f (.of (.inr i)) = y i := by
  rw [hr, mul_one, mul_inv_cancel] at h
  exact ⟨_, equiv_apply ⟨fun i => (x i, y i), by simpa using h⟩⟩

/-- Example. On the surface of genus two the curve `c = b₁ a₁⁻¹ b₁⁻¹ a₂` runs through both handles.
In standard generators that begin with it, the twist about it multiplies the values at `b₁` and `b₂`
by the holonomy of `c` and its inverse. -/
theorem genus_two {a₁ b₁ a₂ b₂ : SurfaceGroup 2} (ha₁ : .of (.inl 0) = a₁) (hb₁ : .of (.inr 0) = b₁)
    (ha₂ : .of (.inl 1) = a₂) (hb₂ : .of (.inr 1) = b₂) :
    ∃ φ : SurfaceGroup 2 ≃* SurfaceGroup 2, φ a₁ = b₁ * a₁⁻¹ * b₁⁻¹ * a₂ ∧
      ∀ {G : Type v} [Group G] (ρ : SurfaceGroup 2 →* G),
        dehnTwistRepresentation φ 0 ρ a₁ = ρ a₁ ∧
        dehnTwistRepresentation φ 0 ρ b₁ = ρ (φ a₁) * ρ b₁ ∧
        dehnTwistRepresentation φ 0 ρ a₂ = ρ (φ a₁) * ρ a₂ * (ρ (φ a₁))⁻¹ ∧
        dehnTwistRepresentation φ 0 ρ b₂ = ρ b₂ * (ρ (φ a₁))⁻¹ := by
  have hr : ⁅a₁, b₁⁆ * ⁅a₂, b₂⁆ = 1 := by
    have h := ((surfaceRepresentationEquiv 2 _).symm (.id (SurfaceGroup 2))).2
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one] at h
    rwa [← ha₁, ← hb₁, ← ha₂, ← hb₂]
  obtain ⟨f, hf⟩ := exists_hom_two ![b₁ * a₁⁻¹ * b₁⁻¹ * a₂, a₁⁻¹ * b₁⁻¹ * a₂ * b₁ * a₁]
    ![b₁⁻¹, a₁⁻¹ * b₂ * b₁ * a₁] hr a₁⁻¹ (by simp [commutatorElement_def]; group)
  obtain ⟨d, hd⟩ : ∃ d, d = b₁ * a₁⁻¹ * b₁⁻¹ * a₂ := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ := exists_hom_two ![d, b₁⁻¹ * d * a₂ * d⁻¹ * b₁] ![b₁⁻¹, d * b₂ * d⁻¹ * b₁] hr d
    (by simp [commutatorElement_def, hd]; group)
  simp only [Fin.forall_fin_two, ha₁, hb₁, ha₂, hb₂, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hf hf'
  have h1 : f'.comp f = .id _ := hom_ext (.refl _) <| by
    simp only [Fin.forall_fin_two, MulEquiv.refl_apply, ha₁, hb₁, ha₂, hb₂, MonoidHom.comp_apply,
      MonoidHom.id_apply, hf, hf', map_mul, map_inv, hd]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> group
  have h2 : f.comp f' = .id _ := hom_ext (.refl _) <| by
    simp only [Fin.forall_fin_two, MulEquiv.refl_apply, ha₁, hb₁, ha₂, hb₂, MonoidHom.comp_apply,
      MonoidHom.id_apply, hf, hf', map_mul, map_inv, hd]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> group
  refine ⟨f.toMulEquiv f' h1 h2, hf.1.1, fun {G} _ ρ => ?_⟩
  have h j := apply_generators (f.toMulEquiv f' h1 h2) 0 j ρ
  simp only [Fin.forall_fin_two, ha₁, hb₁, ha₂, hb₂, MonoidHom.toMulEquiv_apply, if_true,
    one_ne_zero, if_false] at h
  generalize dehnTwistRepresentation (f.toMulEquiv f' h1 h2) 0 ρ = σ at h ⊢
  have key x : σ x = σ (f (f' x)) := congrArg σ (DFunLike.congr_fun h2 x).symm
  rw [key a₁, key b₁, key a₂, key b₂]
  simp only [hf', hd, map_mul, map_inv, h, MonoidHom.toMulEquiv_apply]
  simp only [hf, map_mul, map_inv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> group

end Published3.DehnTwistRepresentation.Sanity
