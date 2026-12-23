import Canon.CategoryTheory.Monoidal.Fusion.ModularOperator
import Canon.CategoryTheory.Monoidal.Fusion.ModularOperator.Sanity

example : CategoryTheory.RibbonCategory.IsModularNormalization
    (CategoryTheory.ModularOperatorSanity.Ln CategoryTheory.ModularOperatorSanity.ToricCode.TC)
    2 1 :=
  CategoryTheory.ModularOperatorSanity.isModularNormalization_toricCode
