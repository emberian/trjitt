/* pmu.c: LD_PRELOAD for the block race's replay program. Its clocks() calls getrusage( RUSAGE_THREAD ) right before and right after the
   timed span of a slot. This wrapper reads user-space instructions and cycles of the calling thread there and prints all readings at exit
   as "PMU [[instructions, cycles], ..]". The program itself is unchanged and the reads lie outside its clock. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <unistd.h>
#define MAX 4096
static unsigned long rec[ MAX ][ 2 ];
static int           cnt, fd = -2;
static int
open1( unsigned long config, int group ) {
  struct perf_event_attr a; memset( &a, 0, sizeof a );
  a.type = PERF_TYPE_HARDWARE; a.size = sizeof a; a.config = config; a.exclude_kernel = 1; a.exclude_hv = 1; a.read_format = PERF_FORMAT_GROUP; a.pinned = group<0;
  return (int)syscall( SYS_perf_event_open, &a, 0, -1, group, PERF_FLAG_FD_CLOEXEC );
}
int
getrusage( __rusage_who_t who, struct rusage * u ) {
  int rc = (int)syscall( SYS_getrusage, who, u );
  if( who==RUSAGE_THREAD && getpid()==gettid() && cnt<MAX ) {
    if( fd==-2 ) { fd = open1( PERF_COUNT_HW_INSTRUCTIONS, -1 ); if( fd>=0 && open1( PERF_COUNT_HW_CPU_CYCLES, fd )<0 ) fd = -1; }
    unsigned long v[ 3 ] = {0};
    if( fd>=0 && read( fd, v, sizeof v )==(long)sizeof v ) { rec[ cnt ][ 0 ] = v[ 1 ]; rec[ cnt ][ 1 ] = v[ 2 ]; }
    cnt++;
  }
  return rc;
}
static void __attribute__((destructor))
done( void ) {
  if( !cnt ) return;
  fprintf( stderr, "PMU [" );
  for( int i=0; i<cnt; i++ ) fprintf( stderr, "%s[%lu,%lu]", i ? "," : "", rec[ i ][ 0 ], rec[ i ][ 1 ] );
  fprintf( stderr, "]\n" );
}
