import Lake
open Lake DSL

package idce_lean4 where
  moreLeanArgs := #[]

@[default_target]
lean_lib IDCE where
  roots := #[`IDCE.LQC, `IDCE.LQCExact, `IDCE.BigRipBDE, `IDCE.Sphalerons,
             `IDCE.ParityTheorem, `IDCE.Clockwork, `IDCE.ClockworkSpectrum,
             `IDCE.KGBDiscriminant, `IDCE.KGBnG2, `IDCE.TheoremIII,
             `IDCE.TheoremIV, `IDCE.TheoremV, `IDCE.BridgeB,
             `IDCE.StatisticalTests, `IDCE.DiscreteDyn, `IDCE.Extras, `IDCE.All,
             `IDCE.ISWNoGo, `IDCE.CyclicNoGo, `IDCE.Identifiability,
             `IDCE.ISWIsland, `IDCE.KGBClassification, `IDCE.GlobalNoGo, `IDCE.DiscoveryAll,
             `IDCE.ImpossibilityBridge, `IDCE.ImpossibilityKGBDesi,
             `IDCE.ImpossibilityBaryo, `IDCE.ImpossibilityGWObs, `IDCE.ImpossibilityAll]
