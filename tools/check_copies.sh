#!/bin/bash
# Check the claims of the README about copied theories:
# 1. MLEnvCmp/P1_<T>.thy equals MLEnv/<T>.thy except for the first three lines
#    (the theory name and the imports).
# 2. The theories Untyped, Lambda_Calculus, Semantics and Unify of MLEnv2 are
#    identical to those of MLEnv.
cd "$(dirname "$0")/.." || exit 2
status=0
for t in Polytypes ML_Typing Generic_Instance Syntax_Directed; do
  if diff <(tail -n +4 "MLEnv/$t.thy") <(tail -n +4 "MLEnvCmp/P1_$t.thy") > /dev/null; then
    echo "ok: MLEnvCmp/P1_$t.thy is a copy of MLEnv/$t.thy"
  else
    echo "DIFFERENT: MLEnvCmp/P1_$t.thy"; status=1
  fi
done
for t in Untyped Lambda_Calculus Semantics Unify; do
  if cmp -s "MLEnv/$t.thy" "MLEnv2/$t.thy"; then
    echo "ok: MLEnv2/$t.thy is identical to MLEnv/$t.thy"
  else
    echo "DIFFERENT: MLEnv2/$t.thy"; status=1
  fi
done
exit $status
