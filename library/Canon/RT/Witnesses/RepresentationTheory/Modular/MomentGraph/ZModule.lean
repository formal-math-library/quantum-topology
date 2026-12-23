import Canon.RepresentationTheory.Modular.MomentGraph.ZModule

open TensorProduct MomentGraph

namespace RT.Witnesses.RepresentationTheory.Modular.MomentGraph.ZModule

/-- `S = Sym_ℚ(ℚ ⊗ ℤ) = ℚ[α]`. -/
abbrev Sa := SymmetricAlgebra ℚ (ℚ ⊗[ℤ] ℤ)

/-- The moment graph of `A₁`: `e = false < s = true`, one edge labelled `α = 1`. -/
def a1Graph : MomentGraph ℤ Bool Unit where
  order := inferInstance
  src _ := false
  tgt _ := true
  lt_tgt _ := Bool.false_lt_true
  label _ := 1
  label_ne_zero _ := one_ne_zero

/-- The ideal `αS` of the edge label. -/
noncomputable abbrev labelIdeal : Ideal Sa := Ideal.span {a1Graph.labelSym ℚ ()}

/-- `B(s)` on the `A₁` moment graph: stalks `S`, edge module `S/αS`, restrictions the quotient
map. -/
noncomputable def a1Sheaf : a1Graph.Sheaf.{0} ℚ where
  stalk _ := ModuleCat.of Sa Sa
  edgeModule _ := ModuleCat.of Sa (Sa ⧸ labelIdeal)
  label_smul e m := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  restr _ _ _ := ModuleCat.ofHom labelIdeal.mkQ

/-- `B(s)` is the Braden–MacPherson sheaf of the top vertex `s` of the `A₁` moment graph: the
restriction `S → S/αS` is onto with kernel `αS`, the image of `ρ_{e,δe}` is all of `S/αS =
B(s)^{δe}`, and its kernel `αS` lies in `S⁺`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 3.1 (the case `w = s` of `A₁`). -/
theorem a1Sheaf_isBradenMacPherson : a1Sheaf.IsBradenMacPherson true where
  subsingleton_stalk x h := absurd (Bool.le_true x) h
  stalk_top := ⟨LinearEquiv.refl Sa Sa⟩
  surjective_upper _ := Submodule.mkQ_surjective _
  ker_upper _ := by
    ext a
    change a ∈ LinearMap.ker labelIdeal.mkQ ↔ _
    rw [Submodule.ker_mkQ, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, (mul_comm b _ : b * a1Graph.labelSym ℚ () = _).symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, mul_comm _ _⟩
  range_extensionMap x := by
    cases x
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨a, rfl⟩
        refine ⟨⟨fun _ => a, fun _ hs _ => absurd hs (lt_irrefl false)⟩, ?_⟩
        funext e
        rfl
      · rintro _ ⟨m, rfl⟩
        refine ⟨m.1 ⟨true, Bool.false_lt_true⟩, ?_⟩
        funext e
        rfl
    · have : Subsingleton ((e : {e // a1Graph.src e = true}) → a1Sheaf.edgeModule e) :=
        ⟨fun _ _ => funext fun e => absurd e.2 (by simp [a1Graph])⟩
      exact Subsingleton.elim _ _
  free _ := Module.Free.self Sa
  ker_extensionMap x hx := by
    cases x
    · intro (a : Sa) ha
      have ha' : a ∈ labelIdeal := (Submodule.Quotient.mk_eq_zero _).1 (congrFun ha ⟨(), rfl⟩)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
      rw [mul_comm, ← smul_eq_mul]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      exact Ideal.subset_span ⟨_, rfl⟩
    · exact absurd rfl hx

end RT.Witnesses.RepresentationTheory.Modular.MomentGraph.ZModule
