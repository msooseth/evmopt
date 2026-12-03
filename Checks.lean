import EvmOpt

/-- info: 'EvmOpt.StackBlock.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.StackBlock.run_spec

/-- info: 'EvmOpt.StackBlock.srun_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.StackBlock.srun_eq_run

/-- info: 'EvmOpt.StackBlock.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.StackBlock.check_sound

/-- info: 'EvmOpt.EffBlock.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.EffBlock.run_spec

/-- info: 'EvmOpt.EffBlock.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.EffBlock.check_spec

/-- info: 'EvmOpt.EffBlock.check_sound_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.EffBlock.check_sound_tags

/-- info: 'EvmOpt.EffBlock.optimize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.EffBlock.optimize_sound

/-- info: 'EvmOpt.EffBlock.optimize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EvmOpt.EffBlock.optimize_spec
