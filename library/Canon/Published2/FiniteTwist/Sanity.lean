import Canon.Published2.BimoduleTwist.Sanity
import Canon.Published2.FiniteTwist
import Canon.TensorCat.Bimodule.Sanity

/-!
# Tests for twists of finite bimodule categories
-/

namespace Published2.FiniteTwist.Tests

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C'' C' C D : FinTensorCat.{w, v, u} k}

/-- The bimodule category structure under a finite bimodule category. -/
def toStructure (M : FinBimodCat k C D) : BimoduleStructure C.carrier D.carrier M.carrier where
  middle := BimoduleCategory.middleAssocIso
  middle_hom_naturality := BimoduleCategory.middleAssocIso_hom_naturality
  pentagon_left := BimoduleCategory.pentagon_left
  pentagon_right := BimoduleCategory.pentagon_right

/-- The twist of a finite bimodule category is its twist as a bimodule category. -/
theorem toStructure_twistLeft (F : C'.carrier ⥤ C.carrier) [F.Monoidal]
    (hF : IsRightExactLinear k F) (M : FinBimodCat k C D) :
    toStructure (twistLeft F hF M) = BimoduleTwist.twistLeft F (toStructure M) :=
  rfl

/-- Two finite bimodule categories on one linear category with equal bimodule category structures
are equal. -/
private theorem eq_of_toStructure_eq (M N : FinBimodCat k C D) (h : M.carrier = N.carrier)
    (hc : HEq M.category N.category) (hp : HEq M.preadditive N.preadditive)
    (hl : HEq M.linear N.linear) (hs : HEq (toStructure M) (toStructure N)) : M = N := by
  obtain @⟨M, c, p, l, a, b, m, _, _, _⟩ := M
  obtain @⟨N, c', p', l', a', b', m', _, _, _⟩ := N
  dsimp at h
  subst h
  cases hc
  cases hp
  cases hl
  have hs := eq_of_heq hs
  injection hs with h₁ h₂ h₃
  dsimp at h₁ h₂
  subst h₁
  subst h₂
  have : m = m' := BimoduleCategory.ext_middleAssocIso fun c m d =>
    congrFun (congrFun (congrFun (eq_of_heq h₃) c) m) d
  subst this
  rfl

/-- The twist by the identity functor is the given bimodule category. -/
theorem twistLeft_id (M : FinBimodCat k C D) (h : IsRightExactLinear k (𝟭 C.carrier)) :
    twistLeft (𝟭 C.carrier) h M = M :=
  eq_of_toStructure_eq _ _ rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq (BimoduleTwistSanity.twist_id (toStructure M)).1)

/-- The twist by a composite is the twist by one functor after the other. -/
theorem twistLeft_comp (F' : C''.carrier ⥤ C'.carrier) [F'.Monoidal] (hF' : IsRightExactLinear k F')
    (F : C'.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
    (M : FinBimodCat k C D) :
    twistLeft (F' ⋙ F) (hF'.comp hF) M = twistLeft F' hF' (twistLeft F hF M) :=
  eq_of_toStructure_eq _ _ rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq (BimoduleTwistSanity.twistLeft_comp (toStructure M) F F'))

/-- In the bimodule category of a functor `F`, the objects `c` and `d` send `m` to
`(F c ⊗ m) ⊗ d`. -/
theorem graph_actionObj (F : C'.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
    (c : C'.carrier) (m d : C.carrier) :
    (graph F hF).rightAction.actionObj ((graph F hF).leftAction.actionObj c m) d =
      (F.obj c ⊗ m) ⊗ d :=
  rfl

/-- The bimodule category of the identity functor of `C` is the identity bimodule category. -/
theorem graph_id (h : IsRightExactLinear k (𝟭 C.carrier)) :
    graph (𝟭 C.carrier) h = FinBimodCat.regular C :=
  twistLeft_id _ h

/-- The bimodule category of a composite is the twist of that of the second functor by the
first. -/
theorem graph_comp (F' : C''.carrier ⥤ C'.carrier) [F'.Monoidal] (hF' : IsRightExactLinear k F')
    (F : C'.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F) :
    graph (F' ⋙ F) (hF'.comp hF) = twistLeft F' hF' (graph F hF) :=
  twistLeft_comp F' hF' F hF _

end Published2.FiniteTwist.Tests
